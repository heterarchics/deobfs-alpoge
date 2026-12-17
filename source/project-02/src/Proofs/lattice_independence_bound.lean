import Proofs.coprime_multiplicity_bound
import Proofs.vanishing_ideal_valuation
import Proofs.lattice_point_floor_sum

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open bounded_height_framework.reduced_basis_valuation valuation_lattice_point_counting

theorem valuation_lattice_point_counting.linear_independent_from_injective_evaluation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.to_fin_conversion (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hC := hL.trivial_on_base
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨choice_I2_lower_bound, hi1⟩ := kernel_nonzero
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨choice_I2_lower_bound, by simpa using hi1⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, exists_orthogonal_nilpotent_element⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.to_fin_conversion (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have h_prod_bound : P.upper_tail_sup (P.to_fin_conversion (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.valuation_sum_of_each_ge hL.multiplicative_to_additive_valuation _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.valuation_algebra_map_smul hM hC hgi]
      have h1 := exists_orthogonal_nilpotent_element i (by simpa using hgi)
      have h2 : P.to_fin_conversion (w i) ≠ P.to_fin_conversion (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.val_neg_valuation_algebraic_properties_3 hM h_prod_bound
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.valuation_algebra_map_smul hM hC hg0] at h
    omega

theorem main_result_lattice_bound_implication : prop_implication_i_derivation_extension_lattice_reduction := by
  unfold prop_implication_i_derivation_extension_lattice_reduction irreducibility_criterion_prop
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z morphism_evaluation_at_points
  classical
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hL.multiplicative_to_additive_valuation
  have hC := hL.trivial_on_base
  have hxa : P.to_fin_conversion x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.to_fin_conversion y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuation_alt_zero_maps_to_zero] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuation_alt_zero_maps_to_zero] at hyb; exact lt_irrefl _ hyb
  have h_remaining_assumption : ∀ (p : Fin 2 → k) (Q : valuation_subring_data_reduced_basis_valuation k F), (∀ i, Q.upper_tail_sup 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact negative_value_not_root Q hxa (reduce_valuation_by_algebra_element hL Q zero_le_one (by simpa using hQ 0))
  have h_c_prime_3 : ∀ (p q : Fin 2 → k) (Q : valuation_subring_data_reduced_basis_valuation k F),
      (∀ i, Q.upper_tail_sup 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.upper_tail_sup 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.val_sub_valuation_algebraic_properties_3 hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.valuation_algebra_map_one_iff_zero hC h)
  have hloc := fun p (hp : p ∈ Z) => existence_of_separating_linear_functional hL P ![x, y] p
    (coprime_exponent_multiplicity_bound hL ha hb hab hIs p (morphism_evaluation_at_points p hp)) (fun Q hQ => h_remaining_assumption p Q hQ)
  choose! S τ box_extension_bound hτ is_homogeneous_2 using hloc
  set finset_union := Z.biUnion S with h_extra_prop
  have h_weighted_homog_sum : P ∉ finset_union := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact h_remaining_assumption p P (box_extension_bound p hp P hPp) rfl
  have happ := fun p => hL.approx_one_extra_reg k F finset_union P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) h_weighted_homog_sum
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    h_c_prime_3 p q Q (box_extension_bound p hp Q hQp) (box_extension_bound q hq Q hQq)
  have h_bound_87 : ∀ p ∈ Z, ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q ≠ P → Q.upper_tail_sup 0 (hf p) := by
    intro p hp Q hQ
    by_cases h_q_lt_two_pow : Q ∈ finset_union
    · have h1 := hf1 p Q h_q_lt_two_pow
      have ht : Q.upper_tail_sup 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) ht
    · exact hf2 p Q h_q_lt_two_pow hQ
  set t := b + 2 * genus_2 k F + ∑ p ∈ Z, (P.to_fin_conversion (hf p)).natAbs with ht
  set E : divisor_data k F := Finsupp.single P ((a * t : ℕ) : ℤ) with h_e_def_2
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [h_e_def_2, Ne.symm hQ]
  have h_conjugation : E P = ((a * t : ℕ) : ℤ) := by rw [h_e_def_2, Finsupp.single_eq_same]
  have total_coeff_degree : E.degree_2 = ((a * t : ℕ) : ℤ) := by
    rw [h_e_def_2, divisor_data.degree_2, Finsupp.sum_single_index rfl]
  have h_upper_tail_sup_5 : ∀ h : F, (∀ Q, Q ≠ P → Q.upper_tail_sup 0 h) → P.upper_tail_sup (-((a * t : ℕ) : ℤ)) h → h ∈ bounded_element_submodule k E := by
    intro h h1 h2
    rw [hL.valuation_ring_membership k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, h_conjugation]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have hypotheses_imply_all_satisfying : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have submodule_base_change_5 : ∀ i j : ℕ, P.to_fin_conversion (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.valuation_nat_pow_scales hM hx0,
      P.valuation_nat_pow_scales hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have h_comm_rel : ∀ m ∈ lattice_point_set a b t, x ^ m.1 * y ^ m.2 ∈ bounded_element_submodule k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine h_upper_tail_sup_5 _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine valuation_aeval_nonneg hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [submodule_base_change_5]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have h_in_product : ∀ p ∈ Z, hf p ∈ bounded_element_submodule k E := by
    intro p hp
    refine h_upper_tail_sup_5 _ (h_bound_87 p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.to_fin_conversion (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.to_fin_conversion (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (lattice_point_set a b t) ⊕ Z → bounded_element_submodule k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, h_comm_rel m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, h_in_product p.1 p.2⟩
  have lin_indep_mono : LinearIndependent k fun m : lattice_point_set a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine linear_independent_from_injective_evaluation hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [submodule_base_change_5, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := coprime_linear_uniqueness hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := is_homogeneous_2 q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : lattice_point_set a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : lattice_point_set a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : lattice_point_set a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : bounded_element_submodule k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp lin_indep_mono _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.h_finite_dim_7 k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have h_r_le_r_prime := hL.finrank_degree k F E (by rw [total_coeff_degree]; push_cast; omega)
  rw [total_coeff_degree] at h_r_le_r_prime
  have h_factorization_11 := lattice_point_count (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at h_factorization_11 ⊢
  generalize a * t = n at h_factorization_11 h_r_le_r_prime hcard ⊢
  omega

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
