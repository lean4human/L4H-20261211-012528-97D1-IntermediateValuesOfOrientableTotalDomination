import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.Connected → ¬ G.IsAcyclic →
      let validOrientation : (V → V → Prop) → Prop := fun arc =>
        (∀ u v : V, arc u v → G.Adj u v) ∧
        (∀ u v : V, G.Adj u v → (arc u v ∨ arc v u)) ∧
        (∀ u v : V, arc u v → ¬ arc v u) ∧
        (∀ v : V, ∃ u : V, arc u v)
      let totalDomination : (V → V → Prop) → ℕ := fun arc =>
        sInf {k : ℕ | ∃ S : Set V, (∀ v : V, ∃ u ∈ S, arc u v) ∧ S.ncard = k}
      let values : Set ℕ :=
        {k : ℕ | ∃ arc : V → V → Prop, validOrientation arc ∧ totalDomination arc = k}
      ∀ c : ℤ, (↑(sInf values) : ℤ) ≤ c → c ≤ (↑(sSup values) : ℤ) →
        ∃ arc : V → V → Prop, validOrientation arc ∧ (↑(totalDomination arc) : ℤ) = c
