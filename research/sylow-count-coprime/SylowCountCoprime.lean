import Target
import Mathlib.Tactic

open scoped Pointwise
open Subgroup MulAction

namespace PrescribedSylow

/-- A subgroup acts transitively on the Sylow family if its index is coprime to
the size of the family. -/
theorem orbit_eq_univ_of_coprime {G : Type*} [Group G] [Finite G] {q : ℕ}
    [Fact q.Prime] (A : Subgroup G) (Q : Sylow q G)
    (coprime : A.index.Coprime (Nat.card (Sylow q G))) :
    orbit A Q = Set.univ := by
  let N := normalizer (Q : Set G)
  have number : Nat.card (Sylow q G) = N.index := Q.card_eq_index_normalizer
  have first := relIndex_mul_index (H := N ⊓ A) (K := A) inf_le_right
  have second : N.index ∣ (N ⊓ A).index := index_dvd_of_le inf_le_left
  rw [← first, inf_relIndex_right, mul_comm] at second
  have divides : N.index ∣ N.relIndex A :=
    (number ▸ coprime).symm.dvd_of_dvd_mul_left second
  have cardOrbit : N.relIndex A = (orbit A Q).ncard := by
    change ((normalizer (Q : Set G)).subgroupOf A).index = _
    rw [← Q.stabilizer_eq_normalizer, stabilizer_subgroupOf A Q, index_stabilizer]
  have positive : 0 < (orbit A Q).ncard :=
    (Set.ncard_pos (s := orbit A Q)).mpr ⟨Q, mem_orbit_self Q⟩
  have le : Nat.card (Sylow q G) ≤ (orbit A Q).ncard :=
    number ▸ Nat.le_of_dvd positive (cardOrbit ▸ divides)
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simpa using le)

/-- An arbitrary subgroup and a Sylow subgroup generate a simple group under
the coprimality condition. -/
theorem generation_of_sylow_count_coprime {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {q : ℕ} [Fact q.Prime]
    (A : Subgroup G) (Q : Sylow q G) (qDivides : q ∣ Nat.card G)
    (coprime : A.index.Coprime (Nat.card (Sylow q G))) :
    A ⊔ (Q : Subgroup G) = ⊤ := by
  let H := A ⊔ (Q : Subgroup G)
  have all := orbit_eq_univ_of_coprime A Q coprime
  let C := normalClosure (Q : Set G)
  have cover : C ≤ H := by
    rw [show C = normalClosure (Q : Set G) from rfl, normalClosure, closure_le]
    intro z hz
    obtain ⟨w, hw, c⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g, rfl⟩ := isConj_iff.mp c
    have inOrbit : g • Q ∈ orbit A Q := all ▸ Set.mem_univ _
    obtain ⟨h, hh⟩ := mem_orbit_iff.mp inOrbit
    have contained : ((g • Q : Sylow q G) : Subgroup G) ≤ H := by
      rw [← hh]
      let hH : H := ⟨h, (show A ≤ H from le_sup_left) h.property⟩
      exact Sylow.smul_le (P := Q) (H := H) le_sup_right hH
    apply contained
    rw [Sylow.coe_subgroup_smul]
    exact smul_mem_pointwise_smul w (MulAut.conj g) (Q : Subgroup G) hw
  have nontrivial : C ≠ ⊥ := by
    intro eq
    apply Q.ne_bot_of_dvd_card qDivides
    apply le_bot_iff.mp
    intro x hx
    exact eq ▸ (subset_normalClosure hx : x ∈ C)
  have top : C = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top C).resolve_left nontrivial
  exact top_unique (top ▸ cover)

/-- A prime-power count is coprime to the index of the first Sylow subgroup. -/
theorem generation_of_sylow_count_prime_power {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p q : ℕ} [pp : Fact p.Prime] [Fact q.Prime]
    (P : Sylow p G) (Q : Sylow q G) (qDivides : q ∣ Nat.card G)
    (k : ℕ) (count : Nat.card (Sylow q G) = p ^ k) :
    (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ :=
  generation_of_sylow_count_coprime (P : Subgroup G) Q qDivides
    (count ▸ pp.1.coprime_pow_of_not_dvd (m := k) P.not_dvd_index)

end PrescribedSylow

#print axioms PrescribedSylow.orbit_eq_univ_of_coprime
#print axioms PrescribedSylow.generation_of_sylow_count_coprime
#print axioms PrescribedSylow.generation_of_sylow_count_prime_power
