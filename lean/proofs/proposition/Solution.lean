import Target

private def ValidOrient {V : Type} (G : SimpleGraph V) (arc : V → V → Prop) : Prop :=
  (∀ u v : V, arc u v → G.Adj u v) ∧
  (∀ u v : V, G.Adj u v → (arc u v ∨ arc v u)) ∧
  (∀ u v : V, arc u v → ¬ arc v u) ∧
  (∀ v : V, ∃ u : V, arc u v)

private def IsTotalDom {V : Type} (arc : V → V → Prop) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, arc u v

private noncomputable def TotalDom {V : Type} (arc : V → V → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, IsTotalDom arc S ∧ S.ncard = k}

private lemma walk_mem_support_ne_start {V : Type} {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) {v : V} (hv : v ∈ w.support) (hne : v ≠ a) :
    ∃ d ∈ w.darts, d.snd = v := by
  induction w with
  | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      exact absurd hv hne
  | @cons x y z hxy rest ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact absurd rfl hne
      · by_cases hvy : v = y
        · subst hvy
          exact ⟨⟨(x, v), hxy⟩, List.mem_cons_self .., rfl⟩
        · rcases ih hv' hvy with ⟨d, hd, hds⟩
          exact ⟨d, List.mem_cons_of_mem _ hd, hds⟩

private lemma walk_snd_of_pos_len {V : Type} {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (hlen : 0 < w.length) :
    ∃ d ∈ w.darts, d.snd = b := by
  induction w with
  | nil => simp at hlen
  | @cons x y z hxy rest ih =>
      cases rest with
      | nil => exact ⟨⟨(x, y), hxy⟩, List.mem_cons_self .., rfl⟩
      | cons hyz rest' =>
          rcases ih (by simp) with ⟨d, hd, hds⟩
          exact ⟨d, List.mem_cons_of_mem _ hd, hds⟩

private lemma exists_validOrient {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) :
    ∃ arc : V → V → Prop, ValidOrient G arc := by
  classical
  rw [SimpleGraph.IsAcyclic] at hcyc
  push Not at hcyc
  rcases hcyc with ⟨v0, c, hc⟩
  let C : Set V := {v : V | v ∈ c.support}
  have hv0C : v0 ∈ C := SimpleGraph.Walk.start_mem_support c
  let cycleArc : V → V → Prop := fun u v =>
    ∃ h : G.Adj u v, (⟨(u, v), h⟩ : G.Dart) ∈ c.darts
  have hcyc_asym : ∀ u v, cycleArc u v → ¬ cycleArc v u := by
    rintro u v ⟨huv, hd1⟩ ⟨hvu, hd2⟩
    have hnd : c.edges.Nodup := hc.isTrail.edges_nodup
    have hlen : c.edges = c.darts.map SimpleGraph.Dart.edge := rfl
    rw [hlen] at hnd
    have hne_dart : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), hvu⟩ := by
      intro heq
      have : u = v := congrArg (fun d : G.Dart => d.fst) heq
      exact G.loopless.irrefl u (this ▸ huv)
    have hsame : (⟨(u, v), huv⟩ : G.Dart).edge = (⟨(v, u), hvu⟩ : G.Dart).edge := by
      simp [SimpleGraph.Dart.edge, Sym2.eq_swap]
    have hmem_pair : ∀ (l : List G.Dart) (a b : G.Dart),
        (l.map SimpleGraph.Dart.edge).Nodup → a ∈ l → b ∈ l → a.edge = b.edge → a = b := by
      intro l
      induction l with
      | nil => intro _ _ _ ha; simp at ha
      | cons x xs ih =>
          intro a b hnd' ha hb heq
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; exact hnd'.1 ⟨b, hb', heq.symm⟩
          · exfalso; exact hnd'.1 ⟨a, ha', heq⟩
          · exact ih a b hnd'.2 ha' hb' heq
    exact hne_dart (hmem_pair c.darts _ _ hnd hd1 hd2 hsame)
  have hcyc_in : ∀ v ∈ C, ∃ u, cycleArc u v := by
    intro v hv
    by_cases hvv0 : v = v0
    · subst hvv0
      have hpos : 0 < c.length := by have := hc.three_le_length; omega
      rcases walk_snd_of_pos_len c hpos with ⟨d, hd, hds⟩
      cases d with
      | mk p hadj =>
          cases p with
          | mk x y =>
              dsimp at hds
              subst hds
              exact ⟨x, hadj, hd⟩
    · rcases walk_mem_support_ne_start c hv hvv0 with ⟨d, hd, hds⟩
      cases d with
      | mk p hadj =>
          cases p with
          | mk x y =>
              dsimp at hds
              subst hds
              exact ⟨x, hadj, hd⟩
  have hcyc_mem_fst : ∀ u v, cycleArc u v → u ∈ C := by
    rintro u v ⟨huv, hd⟩
    exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts c hd
  let distSet : V → Set ℕ := fun v => {d : ℕ | ∃ u ∈ C, ∃ w : G.Walk u v, w.length = d}
  have hdist_ne : ∀ v, (distSet v).Nonempty := by
    intro v
    rcases hconn v0 v with ⟨w⟩
    exact ⟨w.length, v0, hv0C, w, rfl⟩
  let distC : V → ℕ := fun v => sInf (distSet v)
  have hdist_mem : ∀ v, distC v ∈ distSet v := fun v => Nat.sInf_mem (hdist_ne v)
  have hdist_le : ∀ {u v : V}, u ∈ C → ∀ w : G.Walk u v, distC v ≤ w.length :=
    fun {u _} hu w => Nat.sInf_le ⟨u, hu, w, rfl⟩
  have hdist_step : ∀ v, v ∉ C → ∃ u, G.Adj u v ∧ distC u < distC v := by
    intro v hvC
    rcases hdist_mem v with ⟨u0, hu0, w, hwl⟩
    cases w with
    | nil => exact absurd hu0 hvC
    | @cons a b _ hab rest =>
        generalize hrev_eq : (SimpleGraph.Walk.cons hab rest).reverse = r
        cases r with
        | nil =>
            have h0 := SimpleGraph.Walk.length_reverse (SimpleGraph.Walk.cons hab rest)
            rw [hrev_eq] at h0
            simp at h0
        | cons hvu rest' =>
            rename_i u
            have huv : G.Adj u v := hvu.symm
            have hle : distC u ≤ rest'.length := by
              have h := hdist_le hu0 rest'.reverse
              rwa [SimpleGraph.Walk.length_reverse] at h
            have hlen_eq : rest'.length + 1 = distC v := by
              have h1 := SimpleGraph.Walk.length_reverse (SimpleGraph.Walk.cons hab rest)
              rw [hrev_eq] at h1
              simp only [SimpleGraph.Walk.length_cons] at h1 hwl
              omega
            refine ⟨u, huv, ?_⟩
            omega
  let ord : V → ℕ := fun v => (Fintype.equivFin V v).val
  have hord_inj : Function.Injective ord := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  let arc : V → V → Prop := fun u v =>
    cycleArc u v ∨
    (¬ cycleArc v u ∧ G.Adj u v ∧ (distC u < distC v ∨ (distC u = distC v ∧ ord u < ord v)))
  refine ⟨arc, ?_, ?_, ?_, ?_⟩
  · rintro u v (⟨huv, _⟩ | ⟨_, huv, _⟩) <;> exact huv
  · intro u v huv
    by_cases h1 : cycleArc u v
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : cycleArc v u
      · exact Or.inr (Or.inl h2)
      · have hne : ord u ≠ ord v := fun h => G.loopless.irrefl u (hord_inj h ▸ huv)
        rcases lt_trichotomy (distC u) (distC v) with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨h2, huv, Or.inl hlt⟩)
        · rcases lt_or_gt_of_ne hne with ho | ho
          · exact Or.inl (Or.inr ⟨h2, huv, Or.inr ⟨heq, ho⟩⟩)
          · exact Or.inr (Or.inr ⟨h1, huv.symm, Or.inr ⟨heq.symm, ho⟩⟩)
        · exact Or.inr (Or.inr ⟨h1, huv.symm, Or.inl hgt⟩)
  · rintro u v (h1 | ⟨h2, _, h3⟩) (h4 | ⟨h5, _, h6⟩)
    · exact hcyc_asym u v h1 h4
    · exact h5 h1
    · exact h2 h4
    · rcases h3 with h3 | ⟨he1, ho1⟩ <;> rcases h6 with h6 | ⟨he2, ho2⟩ <;> omega
  · intro v
    by_cases hv : v ∈ C
    · rcases hcyc_in v hv with ⟨u, hu⟩
      exact ⟨u, Or.inl hu⟩
    · rcases hdist_step v hv with ⟨u, huv, hlt⟩
      have hnc : ¬ cycleArc v u := fun hc' => hv (hcyc_mem_fst v u hc')
      exact ⟨u, Or.inr ⟨hnc, huv, Or.inl hlt⟩⟩

private lemma totalDom_mem {V : Type} [Fintype V] {G : SimpleGraph V} {arc : V → V → Prop}
    (hval : ValidOrient G arc) :
    ∃ S : Set V, IsTotalDom arc S ∧ S.ncard = TotalDom arc := by
  have hne : {k : ℕ | ∃ S : Set V, IsTotalDom arc S ∧ S.ncard = k}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, fun v => by
      rcases hval.2.2.2 v with ⟨u, hu⟩
      exact ⟨u, Set.mem_univ u, hu⟩, rfl⟩
  exact Nat.sInf_mem hne

private lemma totalDom_le_card {V : Type} [Fintype V] {G : SimpleGraph V} {arc : V → V → Prop}
    (hval : ValidOrient G arc) : TotalDom arc ≤ Fintype.card V := by
  have h1 : TotalDom arc ≤ (Set.univ : Set V).ncard :=
    Nat.sInf_le ⟨Set.univ, fun v => by
      rcases hval.2.2.2 v with ⟨u, hu⟩
      exact ⟨u, Set.mem_univ u, hu⟩, rfl⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  exact h1

private def flipArc {V : Type} (arc : V → V → Prop) (a b : V) (u v : V) : Prop :=
  (u = b ∧ v = a) ∨ (¬ (u = a ∧ v = b) ∧ arc u v)

private lemma validOrient_flip {V : Type} {G : SimpleGraph V} {arc : V → V → Prop}
    (hval : ValidOrient G arc) {a b : V} (hab : arc a b) (hother : ∃ x, x ≠ a ∧ arc x b) :
    ValidOrient G (flipArc arc a b) := by
  have hadj : G.Adj a b := hval.1 a b hab
  have hne : a ≠ b := G.ne_of_adj hadj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨_, huv⟩)
    · exact hadj.symm
    · exact hval.1 u v huv
  · intro u v huv
    by_cases h1 : u = a ∧ v = b
    · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
    · by_cases h2 : u = b ∧ v = a
      · exact Or.inl (Or.inl h2)
      · rcases hval.2.1 u v huv with h | h
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr (Or.inr ⟨fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩, h⟩)
  · rintro u v (⟨rfl, rfl⟩ | ⟨hne1, h1⟩) (⟨hb, ha⟩ | ⟨hne2, h2⟩)
    · exact hne ha.symm
    · exact hne2 ⟨rfl, rfl⟩
    · exact hne1 ⟨ha, hb⟩
    · exact hval.2.2.1 u v h1 h2
  · intro v
    by_cases hvb : v = b
    · subst hvb
      rcases hother with ⟨x, hxa, hxb⟩
      exact ⟨x, Or.inr ⟨fun ⟨h1, _⟩ => hxa h1, hxb⟩⟩
    · by_cases hva : v = a
      · subst hva
        exact ⟨b, Or.inl ⟨rfl, rfl⟩⟩
      · rcases hval.2.2.2 v with ⟨u, huv⟩
        exact ⟨u, Or.inr ⟨fun ⟨_, h2⟩ => hvb h2, huv⟩⟩

private lemma totalDom_flip_le {V : Type} [Fintype V] {G : SimpleGraph V} {arc : V → V → Prop}
    (hval : ValidOrient G arc) {a b : V} (hab : arc a b) (hother : ∃ x, x ≠ a ∧ arc x b) :
    TotalDom (flipArc arc a b) ≤ TotalDom arc + 1 := by
  rcases totalDom_mem hval with ⟨S, hS, hScard⟩
  rcases hother with ⟨x, hxa, hxb⟩
  have hdom : IsTotalDom (flipArc arc a b) (insert x S) := by
    intro v
    by_cases hvb : v = b
    · subst hvb
      exact ⟨x, Set.mem_insert x S, Or.inr ⟨fun ⟨h1, _⟩ => hxa h1, hxb⟩⟩
    · rcases hS v with ⟨u, huS, huv⟩
      exact ⟨u, Set.mem_insert_of_mem x huS, Or.inr ⟨fun ⟨_, h2⟩ => hvb h2, huv⟩⟩
  have hle : TotalDom (flipArc arc a b) ≤ (insert x S).ncard :=
    Nat.sInf_le ⟨insert x S, hdom, rfl⟩
  have hcard : (insert x S).ncard ≤ S.ncard + 1 := Set.ncard_insert_le x S
  omega

private noncomputable def disagreeCard {V : Type} [Fintype V] (arc1 arc2 : V → V → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => arc1 p.1 p.2 ∧ arc2 p.2 p.1)).card

private lemma disagreeCard_flip_lt {V : Type} [Fintype V] {G : SimpleGraph V}
    {arc1 arc2 : V → V → Prop} (hval1 : ValidOrient G arc1) (hval2 : ValidOrient G arc2)
    {a b : V} (hab1 : arc1 a b) (hab2 : arc2 b a) :
    disagreeCard (flipArc arc1 a b) arc2 < disagreeCard arc1 arc2 := by
  classical
  dsimp [disagreeCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  have hne : a ≠ b := G.ne_of_adj (hval1.1 a b hab1)
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hp.2 with ⟨⟨hu, hv⟩ | ⟨_, h1⟩, h2⟩
    · rw [hu, hv] at h2; exact absurd h2 (hval2.2.2.1 b a hab2)
    · exact ⟨h1, h2⟩
  · intro heq
    have hmem : (a, b) ∈ Finset.univ.filter (fun p : V × V => arc1 p.1 p.2 ∧ arc2 p.2 p.1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hab1, hab2⟩
    rw [← heq, Finset.mem_filter] at hmem
    rcases hmem.2.1 with ⟨hab', _⟩ | ⟨hnot, _⟩
    · exact hne hab'
    · exact hnot ⟨rfl, rfl⟩

private lemma case2_cycle_step {V : Type} [Fintype V] {G : SimpleGraph V}
    {arc1 arc2 : V → V → Prop} (hval1 : ValidOrient G arc1) (hval2 : ValidOrient G arc2)
    (hdis : ∃ a b, arc1 a b ∧ arc2 b a)
    (huniq : ∀ a b, arc1 a b → arc2 b a → ∀ x, arc1 x b → x = a) :
    ∃ arc1' : V → V → Prop, ValidOrient G arc1' ∧
      TotalDom arc1' = TotalDom arc1 ∧
      disagreeCard arc1' arc2 < disagreeCard arc1 arc2 := by
  classical
  let D : V → V → Prop := fun u v => arc1 u v ∧ arc2 v u
  have hnext_ex : ∀ v, (∃ u, D u v) → ∃ w, D v w := by
    rintro v ⟨u, hu1, hu2⟩
    rcases hval2.2.2.2 v with ⟨w, hw2⟩
    have hwu : w ≠ u := fun h => hval2.2.2.1 v u hu2 (h ▸ hw2)
    have hadj : G.Adj v w := (hval2.1 w v hw2).symm
    rcases hval1.2.1 v w hadj with hvw1 | hwv1
    · exact ⟨w, hvw1, hw2⟩
    · exact absurd (huniq u v hu1 hu2 w hwv1) hwu
  rcases hdis with ⟨a0, v0, ha01, ha02⟩
  let next : V → V := fun v =>
    if h : ∃ u, D u v then Classical.choose (hnext_ex v h) else v
  let seq : ℕ → V := fun t => next^[t] v0
  have hseq_succ : ∀ t, seq (t + 1) = next (seq t) := fun t => Function.iterate_succ_apply' next t v0
  have hseq_has_in : ∀ t, ∃ u, D u (seq t) := by
    intro t
    induction t with
    | zero => exact ⟨a0, ha01, ha02⟩
    | succ k ih =>
        refine ⟨seq k, ?_⟩
        rw [hseq_succ k]
        dsimp [next]
        rw [dite_eq_left ih]
        exact Classical.choose_spec (hnext_ex (seq k) ih)
  have hseq_step : ∀ t, D (seq t) (seq (t + 1)) := by
    intro t
    rw [hseq_succ t]
    dsimp [next]
    rw [dite_eq_left (hseq_has_in t)]
    exact Classical.choose_spec (hnext_ex (seq t) (hseq_has_in t))
  have hrep : ∃ j : ℕ, ∃ i < j, seq i = seq j := by
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card V + 1) => seq k.val) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨x, y, hxy, hne⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨y.val, x.val, hlt, hxy⟩
    · exact ⟨x.val, y.val, hgt, hxy.symm⟩
  let j := Nat.find hrep
  have hj_spec : ∃ i < j, seq i = seq j := Nat.find_spec hrep
  rcases hj_spec with ⟨i, hij, hseq_ij⟩
  have hseq_inj : ∀ s t, i ≤ s → s < j → i ≤ t → t < j → seq s = seq t → s = t := by
    intro s t his hsj hit htj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hst | hts
    · exact Nat.find_min hrep htj ⟨s, hst, heq⟩
    · exact Nat.find_min hrep hsj ⟨t, hts, heq.symm⟩
  let cycArc : V → V → Prop := fun u v =>
    ∃ t : ℕ, i ≤ t ∧ t < j ∧ u = seq t ∧ v = seq (t + 1)
  have hcyc_D : ∀ u v, cycArc u v → D u v := by
    rintro u v ⟨t, _, _, rfl, rfl⟩
    exact hseq_step t
  have hcyc_asym : ∀ u v, cycArc u v → ¬ cycArc v u := fun u v h1 h2 =>
    hval1.2.2.1 u v (hcyc_D u v h1).1 (hcyc_D v u h2).1
  have hcyc_out_uniq : ∀ u v1 v2, cycArc u v1 → cycArc u v2 → v1 = v2 := by
    rintro u v1 v2 ⟨t1, ht1a, ht1b, rfl, rfl⟩ ⟨t2, ht2a, ht2b, heq, rfl⟩
    have := hseq_inj t1 t2 ht1a ht1b ht2a ht2b heq
    rw [this]
  have hcyc_in_iff_out : ∀ v, (∃ u, cycArc u v) ↔ (∃ w, cycArc v w) := by
    intro v
    constructor
    · rintro ⟨u, t, hti, htj, rfl, rfl⟩
      by_cases hlast : t + 1 = j
      · refine ⟨seq (i + 1), i, le_refl i, hij, ?_, rfl⟩
        rw [hlast, ← hseq_ij]
      · exact ⟨seq (t + 2), t + 1, by omega, by omega, rfl, rfl⟩
    · rintro ⟨w, t, hti, htj, rfl, rfl⟩
      by_cases hfirst : t = i
      · subst hfirst
        refine ⟨seq (j - 1), j - 1, by omega, by omega, rfl, ?_⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j), hseq_ij]
      · exact ⟨seq (t - 1), t - 1, by omega, by omega, rfl, by rw [Nat.sub_add_cancel (by omega)]⟩
  let arc1' : V → V → Prop := fun u v =>
    cycArc v u ∨ (¬ cycArc u v ∧ arc1 u v)
  have hval1' : ValidOrient G arc1' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro u v (hvu | ⟨_, huv⟩)
      · exact (hval1.1 v u (hcyc_D v u hvu).1).symm
      · exact hval1.1 u v huv
    · intro u v huv
      by_cases h1 : cycArc u v
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : cycArc v u
        · exact Or.inl (Or.inl h2)
        · rcases hval1.2.1 u v huv with h | h
          · exact Or.inl (Or.inr ⟨h1, h⟩)
          · exact Or.inr (Or.inr ⟨h2, h⟩)
    · rintro u v (hvu | ⟨hnuv, h1⟩) (huv | ⟨hnvu, h2⟩)
      · exact hcyc_asym v u hvu huv
      · exact hnvu hvu
      · exact hnuv huv
      · exact hval1.2.2.1 u v h1 h2
    · intro v
      by_cases hv : ∃ w, cycArc v w
      · rcases hv with ⟨w, hvw⟩
        exact ⟨w, Or.inl hvw⟩
      · have hv_in : ¬ ∃ u, cycArc u v := fun h => hv ((hcyc_in_iff_out v).mp h)
        rcases hval1.2.2.2 v with ⟨u, huv⟩
        exact ⟨u, Or.inr ⟨fun h => hv_in ⟨u, h⟩, huv⟩⟩
  have hdom_iff : ∀ S : Set V, IsTotalDom arc1' S ↔ IsTotalDom arc1 S := by
    intro S
    constructor
    · intro hS
      have hC_sub : ∀ x, (∃ w, cycArc x w) → x ∈ S := by
        rintro x ⟨w, hxw⟩
        rcases (hcyc_in_iff_out x).mpr ⟨w, hxw⟩ with ⟨y, hyx⟩
        rcases hS y with ⟨z, hzS, hzy⟩
        have hzx : z = x := by
          rcases hzy with hyz | ⟨hnzy, hzy1⟩
          · exact hcyc_out_uniq y z x hyz hyx
          · rcases (hcyc_in_iff_out y).mpr ⟨x, hyx⟩ with ⟨p, hpy⟩
            have hDpy := hcyc_D p y hpy
            have hzp : z = p := huniq p y hDpy.1 hDpy.2 z hzy1
            exact absurd (hzp ▸ hpy) hnzy
        exact hzx ▸ hzS
      intro v
      by_cases hv : ∃ u, cycArc u v
      · rcases hv with ⟨u, huv⟩
        exact ⟨u, hC_sub u ⟨v, huv⟩, (hcyc_D u v huv).1⟩
      · have hv_out : ¬ ∃ w, cycArc v w := fun h => hv ((hcyc_in_iff_out v).mpr h)
        rcases hS v with ⟨u, huS, hvu | ⟨_, huv⟩⟩
        · exact absurd ⟨u, hvu⟩ hv_out
        · exact ⟨u, huS, huv⟩
    · intro hS
      have hC_sub : ∀ x, (∃ w, cycArc x w) → x ∈ S := by
        rintro x ⟨w, hxw⟩
        rcases hS w with ⟨z, hzS, hzw⟩
        have hDxw := hcyc_D x w hxw
        have hzx : z = x := huniq x w hDxw.1 hDxw.2 z hzw
        exact hzx ▸ hzS
      intro v
      by_cases hv : ∃ w, cycArc v w
      · rcases hv with ⟨w, hvw⟩
        have hw_out : ∃ z, cycArc w z := (hcyc_in_iff_out w).mp ⟨v, hvw⟩
        exact ⟨w, hC_sub w hw_out, Or.inl hvw⟩
      · have hv_in : ¬ ∃ u, cycArc u v := fun h => hv ((hcyc_in_iff_out v).mp h)
        rcases hS v with ⟨u, huS, huv⟩
        exact ⟨u, huS, Or.inr ⟨fun h => hv_in ⟨u, h⟩, huv⟩⟩
  have htd_eq : TotalDom arc1' = TotalDom arc1 := by
    dsimp [TotalDom]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, hdom_iff]
  have hcard_lt : disagreeCard arc1' arc2 < disagreeCard arc1 arc2 := by
    dsimp [disagreeCard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hc | ⟨_, h1⟩, h2⟩
      · exact absurd h2 (hval2.2.2.1 u v (hcyc_D v u hc).2)
      · exact ⟨h1, h2⟩
    · intro heq
      have hci : cycArc (seq i) (seq (i + 1)) := ⟨i, le_refl i, hij, rfl, rfl⟩
      have hDi := hcyc_D _ _ hci
      have hmem : (seq i, seq (i + 1)) ∈
          Finset.univ.filter (fun p : V × V => arc1 p.1 p.2 ∧ arc2 p.2 p.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hDi.1, hDi.2⟩
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem.1 with hc' | ⟨hnc, _⟩
      · exact hcyc_asym _ _ hci hc'
      · exact hnc hci
  exact ⟨arc1', hval1', htd_eq, hcard_lt⟩

private lemma exists_intermediate {V : Type} [Fintype V] {G : SimpleGraph V}
    (n : ℕ) :
    ∀ (arc1 arc2 : V → V → Prop),
      ValidOrient G arc1 → ValidOrient G arc2 →
      disagreeCard arc1 arc2 = n →
      ∀ k : ℕ, TotalDom arc1 ≤ k → k ≤ TotalDom arc2 →
      ∃ arc : V → V → Prop, ValidOrient G arc ∧ TotalDom arc = k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro arc1 arc2 hval1 hval2 hcard k hk1 hk2
      by_cases hkeq : TotalDom arc1 = k
      · exact ⟨arc1, hval1, hkeq⟩
      · have hlt : TotalDom arc1 + 1 ≤ k := by omega
        by_cases hdis : ∃ a b, arc1 a b ∧ arc2 b a
        · by_cases hflip : ∃ a b, arc1 a b ∧ arc2 b a ∧ ∃ x, x ≠ a ∧ arc1 x b
          · rcases hflip with ⟨a, b, hab1, hab2, hother⟩
            have hval1' := validOrient_flip hval1 hab1 hother
            have htd' := totalDom_flip_le hval1 hab1 hother
            have hclt := disagreeCard_flip_lt hval1 hval2 hab1 hab2
            rw [hcard] at hclt
            exact ih _ hclt (flipArc arc1 a b) arc2 hval1' hval2 rfl k (by omega) hk2
          · have huniq : ∀ a b, arc1 a b → arc2 b a → ∀ x, arc1 x b → x = a := by
              intro a b hab1 hab2 x hxb
              by_contra hxa
              exact hflip ⟨a, b, hab1, hab2, x, hxa, hxb⟩
            rcases case2_cycle_step hval1 hval2 hdis huniq with ⟨arc1', hval1', htd', hclt⟩
            rw [hcard] at hclt
            exact ih _ hclt arc1' arc2 hval1' hval2 rfl k (by omega) hk2
        · have heq_arc : arc1 = arc2 := by
            funext u v
            apply propext
            constructor
            · intro h1
              rcases hval2.2.1 u v (hval1.1 u v h1) with h2 | h2
              · exact h2
              · exact absurd ⟨u, v, h1, h2⟩ hdis
            · intro h2
              rcases hval1.2.1 u v (hval2.1 u v h2) with h1 | h1
              · exact h1
              · exact absurd ⟨v, u, h1, h2⟩ hdis
          subst heq_arc
          omega

theorem wishpool_solution : wishpool_target_prop := by
  intro V hfin G hconn hcyc
  have : Fintype V := Fintype.ofFinite V
  dsimp only
  intro c hc_lo hc_hi
  let values : Set ℕ :=
    {k : ℕ | ∃ arc : V → V → Prop, ValidOrient G arc ∧ TotalDom arc = k}
  have hne : values.Nonempty := by
    rcases exists_validOrient G hconn hcyc with ⟨arc0, hval0⟩
    exact ⟨TotalDom arc0, arc0, hval0, rfl⟩
  have hbdd : BddAbove values := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨arc, hval, rfl⟩
    exact totalDom_le_card hval
  have hinf_mem : sInf values ∈ values := Nat.sInf_mem hne
  have hsup_mem : sSup values ∈ values := Nat.sSup_mem hne hbdd
  rcases hinf_mem with ⟨arc1, hval1, htd1⟩
  rcases hsup_mem with ⟨arc2, hval2, htd2⟩
  have hc_nonneg : (0 : ℤ) ≤ c := le_trans (Int.natCast_nonneg _) hc_lo
  set k : ℕ := c.toNat with hk_def
  have hkc : (k : ℤ) = c := Int.toNat_of_nonneg hc_nonneg
  have hk1 : TotalDom arc1 ≤ k := by
    rw [htd1]
    exact Int.ofNat_le.mp (hkc.symm ▸ hc_lo)
  have hk2 : k ≤ TotalDom arc2 := by
    rw [htd2]
    exact Int.ofNat_le.mp (hkc.symm ▸ hc_hi)
  rcases exists_intermediate (disagreeCard arc1 arc2) arc1 arc2 hval1 hval2 rfl k hk1 hk2 with
    ⟨arc, hval, htd⟩
  refine ⟨arc, hval, ?_⟩
  change (TotalDom arc : ℤ) = c
  rw [htd, hkc]
