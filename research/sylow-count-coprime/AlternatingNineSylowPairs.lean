import Mathlib

/-
The generating argument adapts the three-cycle construction used in the degree-ten
Sylow-two result, shared under CC BY 4.0 in the linked Lean4Human draft. The degree-nine
permutations and certificates below are independently checked in Lean.
-/

namespace SylowPairsA9

open Equiv Subgroup

abbrev A9 := alternatingGroup (Fin 9)
private abbrev Perm9 := Equiv.Perm (Fin 9)

private def star (i : Fin 9) : Perm9 := swap 0 i

private theorem swap_eq_stars {a b : Fin 9} (hb : b ≠ 0) (hab : a ≠ b) :
    swap a b = star a * star b * star a := by
  simpa [star, Equiv.swap_apply_of_ne_of_ne hb (Ne.symm hab)] using
    (Equiv.swap_apply_apply (star a) 0 b)

private theorem star_pair_mem {H : Subgroup Perm9}
    (fan : ∀ i : Fin 9, i ≠ 0 → star 1 * star i ∈ H) {a b : Fin 9}
    (ha : a ≠ 0) (hb : b ≠ 0) : star a * star b ∈ H := by
  simpa [star, mul_inv_rev, mul_assoc] using H.mul_mem (H.inv_mem (fan a ha)) (fan b hb)

private theorem swap_pair_mem {H : Subgroup Perm9}
    (fan : ∀ i : Fin 9, i ≠ 0 → star 1 * star i ∈ H)
    {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swap a b * swap b c ∈ H := by
  by_cases ha : a = 0
  · subst a
    rw [swap_eq_stars (Ne.symm hac) hbc]
    simpa [star, ← mul_assoc] using star_pair_mem fan (Ne.symm hac) (Ne.symm hab)
  by_cases hb : b = 0
  · subst b
    rw [Equiv.swap_comm a 0]
    exact star_pair_mem fan ha (Ne.symm hbc)
  by_cases hc : c = 0
  · subst c
    rw [swap_eq_stars hb hab, Equiv.swap_comm b 0]
    simpa only [star, mul_assoc] using
      H.mul_mem (star_pair_mem fan ha hb) (star_pair_mem fan ha hb)
  rw [swap_eq_stars hb hab, swap_eq_stars hc hbc]
  simpa only [mul_assoc] using H.mul_mem (star_pair_mem fan ha hb)
    (H.mul_mem (star_pair_mem fan ha hb) (star_pair_mem fan hc hb))

private theorem generates_of_fan (K : Subgroup A9)
    (fan : ∀ i : Fin 9, i ≠ 0 → star 1 * star i ∈ K.map (alternatingGroup (Fin 9)).subtype) :
    K = ⊤ := by
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro x hx
  change (x : Perm9).IsThreeCycle at hx
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hx.card_support]; decide)
  have distinct := hx.nodup_iff_mem_support.mpr ha
  have eq := hx.eq_swap_mul_swap_iff_mem_support.mpr ha
  have member : (x : Perm9) ∈ K.map (alternatingGroup (Fin 9)).subtype := by
    rw [eq]
    apply swap_pair_mem fan <;> grind [List.nodup_cons]
  obtain ⟨y, hy, equality⟩ := Subgroup.mem_map.mp member
  exact (((alternatingGroup (Fin 9)).subtype_injective equality) ▸ hy)

/-- Binary words have a leading delimiter and use the two supplied permutations. -/
private def word (first partner : A9) (code : ℕ) : A9 :=
  ((Nat.digits 2 code).dropLast).foldr (fun digit result =>
    (if digit = 0 then first else partner) * result) 1

private def station (i : Fin 7) : Fin 9 := ⟨i.val + 2, by omega⟩

private structure PrimePowerElement (p : ℕ) where
  value : A9
  exponent : ℕ
  power : value ^ (p ^ exponent) = 1

private structure Certificate (p q : ℕ) where
  first : PrimePowerElement p
  partner : A9
  partnerPower : partner ^ q = 1
  seedWord : ℕ
  seedPower : ℕ
  words : Fin 7 → ℕ
  verifies : ∀ i : Fin 7,
    let f := word first.value partner
    (↑(f (words i) * f seedWord ^ seedPower * (f (words i))⁻¹) : Perm9) =
      star 1 * star (station i)

private def first2 : PrimePowerElement 2 where
  value := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5 * swap 5 6 * swap 6 7,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  exponent := 2
  power := by decide +kernel

private def first3 : PrimePowerElement 3 where
  value := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6 * swap 6 7 * swap 7 8,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  exponent := 2
  power := by decide +kernel

private def first5 : PrimePowerElement 5 where
  value := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  exponent := 1
  power := by decide +kernel

private def first7 : PrimePowerElement 7 where
  value := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  exponent := 1
  power := by decide +kernel

private def cert22 : Certificate 2 2 where
  first := first2
  partner := ⟨swap 7 2 * swap 5 8,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 98
  seedPower := 2
  words := ![2321, 170, 84, 172584, 148804, 1160, 297610]
  verifies := by decide +kernel

private def cert23 : Certificate 2 3 where
  first := first2
  partner := ⟨swap 8 4 * swap 4 3,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 3
  seedPower := 1
  words := ![2262, 2349, 1174, 2838, 54, 1110, 1302]
  verifies := by decide +kernel

private def cert25 : Certificate 2 5 where
  first := first2
  partner := ⟨swap 5 2 * swap 2 7 * swap 7 8 * swap 8 3,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 30
  seedPower := 4
  words := ![665, 177, 78, 332, 3994, 1331, 88]
  verifies := by decide +kernel

private def cert27 : Certificate 2 7 where
  first := first2
  partner := ⟨swap 0 3 * swap 3 8 * swap 8 7 * swap 7 4 * swap 4 5 * swap 5 1,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 14
  seedPower := 4
  words := ![765, 439, 278, 498, 435, 124, 69]
  verifies := by decide +kernel

private def cert33 : Certificate 3 3 where
  first := first3
  partner := ⟨swap 5 2 * swap 2 3,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 3
  seedPower := 1
  words := ![337, 675, 684, 168, 344, 340, 80]
  verifies := by decide +kernel

private def cert35 : Certificate 3 5 where
  first := first3
  partner := ⟨swap 6 5 * swap 5 8 * swap 8 1 * swap 1 2,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 6
  seedPower := 5
  words := ![441, 2765, 24, 1409, 644, 61, 515]
  verifies := by decide +kernel

private def cert37 : Certificate 3 7 where
  first := first3
  partner := ⟨swap 8 1 * swap 1 6 * swap 6 0 * swap 0 7 * swap 7 3 * swap 3 4,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 62
  seedPower := 2
  words := ![526, 97, 85, 128, 50, 1444, 267]
  verifies := by decide +kernel

private def cert55 : Certificate 5 5 where
  first := first5
  partner := ⟨swap 6 5 * swap 5 7 * swap 7 8 * swap 8 4,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 1986
  seedPower := 1
  words := ![1652, 1764, 1988, 3193, 1596, 6387, 12775]
  verifies := by decide +kernel

private def cert57 : Certificate 5 7 where
  first := first5
  partner := ⟨swap 7 4 * swap 4 8 * swap 8 0 * swap 0 3 * swap 3 6 * swap 6 5,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 254
  seedPower := 4
  words := ![1174, 1207, 651, 796, 35, 165, 694]
  verifies := by decide +kernel

private def cert77 : Certificate 7 7 where
  first := first7
  partner := ⟨swap 2 4 * swap 4 8 * swap 8 3 * swap 3 7 * swap 7 5 * swap 5 1,
    by rw [Perm.mem_alternatingGroup]; decide⟩
  partnerPower := by decide +kernel
  seedWord := 14
  seedPower := 5
  words := ![413, 1319, 324, 179, 1258, 628, 539]
  verifies := by decide +kernel

private theorem word_mem {K : Subgroup A9} {first partner : A9} (firstMem : first ∈ K)
    (partnerMem : partner ∈ K) (code : ℕ) : word first partner code ∈ K := by
  unfold word
  induction (Nat.digits 2 code).dropLast with
  | nil => exact K.one_mem
  | cons digit tail ih =>
    apply K.mul_mem ?_ ih
    split
    · exact firstMem
    · exact partnerMem

private theorem cert_generates {p q : ℕ} (cert : Certificate p q) {K : Subgroup A9}
    (firstMem : cert.first.value ∈ K) (partnerMem : cert.partner ∈ K) : K = ⊤ := by
  apply generates_of_fan
  intro i hi
  by_cases one : i = 1
  · subst i
    simp [star]
  have bound : 2 ≤ i.val := by
    have hz : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
    have ho : i.val ≠ 1 := fun eq => one (Fin.ext eq)
    omega
  let j : Fin 7 := ⟨i.val - 2, by omega⟩
  have hstation : station j = i := Fin.ext (by simp [station, j]; omega)
  have hw := word_mem firstMem partnerMem (cert.words j)
  have hs := K.pow_mem (word_mem firstMem partnerMem cert.seedWord) cert.seedPower
  rw [← hstation, ← cert.verifies]
  exact Subgroup.mem_map.mpr ⟨_, K.mul_mem (K.mul_mem hw hs) (K.inv_mem hw), rfl⟩

private theorem contains_sylow_of_power {q k : ℕ} [Fact q.Prime] (g : A9)
    (power : g ^ (q ^ k) = 1) : ∃ P : Sylow q A9, g ∈ (P : Subgroup A9) := by
  obtain ⟨e, _, order⟩ := (Nat.dvd_prime_pow Fact.out).mp (orderOf_dvd_of_pow_eq_one power)
  have powers : IsPGroup q (zpowers g) := IsPGroup.of_card ((Nat.card_zpowers g).trans order)
  obtain ⟨P, contains⟩ := powers.exists_le_sylow
  exact ⟨P, contains (mem_zpowers g)⟩

private theorem prime_cases {q : ℕ} (prime : q.Prime) (divides : q ∣ Nat.card A9) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  have size : Nat.card A9 = 2 ^ 6 * 3 ^ 4 * 5 * 7 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  rw [size, prime.dvd_mul, prime.dvd_mul, prime.dvd_mul] at divides
  rcases divides with ((hd | hd) | hd) | hd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp (prime.dvd_of_dvd_pow hd))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp (prime.dvd_of_dvd_pow hd)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp hd)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp hd)))

private theorem certificate_for {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pd : p ∣ Nat.card A9) (qd : q ∣ Nat.card A9) (sorted : p ≤ q) :
    Nonempty (Certificate p q) := by
  rcases prime_cases pp pd with rfl | rfl | rfl | rfl <;>
    rcases prime_cases qp qd with rfl | rfl | rfl | rfl
  all_goals first | exact ⟨cert22⟩ | exact ⟨cert23⟩ | exact ⟨cert25⟩ | exact ⟨cert27⟩ |
    exact ⟨cert33⟩ | exact ⟨cert35⟩ | exact ⟨cert37⟩ | exact ⟨cert55⟩ |
    exact ⟨cert57⟩ | exact ⟨cert77⟩ | omega

private theorem increasing (p q : ℕ) (pp : p.Prime) (qp : q.Prime)
    (pd : p ∣ Nat.card A9) (qd : q ∣ Nat.card A9) (sorted : p ≤ q) :
    ∃ (P : Sylow p A9) (Q : Sylow q A9), (P : Subgroup A9) ⊔ (Q : Subgroup A9) = ⊤ := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨qp⟩
  obtain ⟨cert⟩ := certificate_for pp qp pd qd sorted
  obtain ⟨P, firstMem⟩ := contains_sylow_of_power cert.first.value cert.first.power
  obtain ⟨Q, partnerMem⟩ := contains_sylow_of_power (q := q) (k := 1) cert.partner (by simpa using cert.partnerPower)
  let join := (P : Subgroup A9) ⊔ (Q : Subgroup A9)
  have leLeft : (P : Subgroup A9) ≤ join := le_sup_left
  have leRight : (Q : Subgroup A9) ≤ join := le_sup_right
  exact ⟨P, Q, cert_generates cert (leLeft firstMem) (leRight partnerMem)⟩

/-- All ordered prime pairs allowed by the frozen question in the degree-nine group. -/
theorem generation (p q : ℕ) (pp : p.Prime) (qp : q.Prime)
    (pd : p ∣ Nat.card A9) (qd : q ∣ Nat.card A9) :
    ∃ (P : Sylow p A9) (Q : Sylow q A9), (P : Subgroup A9) ⊔ (Q : Subgroup A9) = ⊤ := by
  rcases le_total p q with sorted | sorted
  · exact increasing p q pp qp pd qd sorted
  · obtain ⟨Q, P, generates⟩ := increasing q p qp pp qd pd sorted
    exact ⟨P, Q, by rw [sup_comm]; exact generates⟩

/-- The first Sylow subgroup may be fixed before selecting the other one. -/
theorem fixed_first {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pd : p ∣ Nat.card A9) (qd : q ∣ Nat.card A9) (P : Sylow p A9) :
    ∃ Q : Sylow q A9, (P : Subgroup A9) ⊔ (Q : Subgroup A9) = ⊤ := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨P₀, Q₀, generates⟩ := generation p q pp qp pd qd
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A9 P₀ P
  refine ⟨g • Q₀, ?_⟩
  rw [← hg]
  let conjugation := (MulAut.conj g).toMonoidHom
  change (P₀ : Subgroup A9).map conjugation ⊔ (Q₀ : Subgroup A9).map conjugation = ⊤
  rw [← Subgroup.map_sup, generates,
    Subgroup.map_top_of_surjective conjugation (MulAut.conj g).surjective]

end SylowPairsA9

#print axioms SylowPairsA9.generation
#print axioms SylowPairsA9.fixed_first
