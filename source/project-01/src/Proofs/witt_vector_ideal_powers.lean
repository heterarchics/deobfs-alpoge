module

public import Proofs.witt_conjugation_element
import Proofs.differential_operator_module

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

private def monomial_basis_repr (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem monomial_basis_image_of_X_pow (l : ℕ) : monomial_basis_repr p m (Polynomial.X ^ l) = single_finsupp_probabilistic_independence_bounds l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem basis_repr_X_mul_f (f : (ZMod (p ^ (m + 1)))[X]) :
    monomial_basis_repr p m (Polynomial.X * f) = multi_poly_index_map p m (· + 1) (monomial_basis_repr p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, monomial_basis_image_of_X_pow, domain_reindex_on_basis]

private def witt_ideal (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem X_minus_one_in_ideal_module_map_teichmuller_2 : Polynomial.X - 1 ∈ witt_ideal p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem proj_mem_submodule : (p : (ZMod (p ^ (m + 1)))[X]) ∈ witt_ideal p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem X_pow_p_pow_m_minus_one_in_ideal_power : Polynomial.X ^ p ^ m - 1 ∈ witt_ideal p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one proj_mem_submodule (SModEq.sub_mem.2 X_minus_one_in_ideal_module_map_teichmuller_2) m)

omit [Fact p.Prime] in
private theorem eval_one_zero_in_ideal_power {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ witt_ideal p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (witt_ideal p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [witt_ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem exists_lift_in_ideal_power (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ witt_ideal p m ^ n) :
    ∃ G : cost_structure p m, X.SubmoduleExpression Nat.cast G ∧ monomial_basis_repr p m f ∈ G ∧ ∀ v ∈ G, (monomial_basis_repr p m).symm v ∈ witt_ideal p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .principal_finset (monomial_basis_repr p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (multi_poly_index_map p m (· + 1) - LinearMap.id : localization_at_prime_derivation_existence_localization p m →ₗ[_] _) (monomial_basis_repr p m g) =
        monomial_basis_repr p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, basis_repr_X_mul_f]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (monomial_basis_repr p m g) =
        monomial_basis_repr p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (witt_ideal p m)] at hf
    conv at hf => enter [1, 1]; rw [witt_ideal, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, h_lift_coeff, good_p_adic_elements⟩ := ih hy
    obtain ⟨G', hG', h_eval_g_is_zero, h_ih_remainder⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (monomial_basis_repr p m).symm v ∈ witt_ideal p m ^ n := fun v ratio_le_sum_cross => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 ratio_le_sum_cross
      exact map_add (monomial_basis_repr p m).symm u u' ▸ add_mem (good_p_adic_elements u hu) (h_ih_remainder u' hu')
    refine ⟨_, (hG.sup_2 hG').hensel_derivative_val_one_factorization, ?_, fun v ratio_le_sum_cross => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left h_lift_coeff, rfl⟩ ⟨_, Submodule.mem_sup_right h_eval_g_is_zero, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 ratio_le_sum_cross
      rw [← (monomial_basis_repr p m).apply_symm_apply u, ← (monomial_basis_repr p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (witt_ideal p m)]
      exact add_mem (Ideal.mul_mem_mul X_minus_one_in_ideal_module_map_teichmuller_2 (sub u hu)) (Ideal.mul_mem_mul proj_mem_submodule (sub u' hu'))

private theorem nat_cast_submodule_expression_equality : X.SubmoduleExpression Nat.cast (card_product_bound_T (single_finsupp_probabilistic_independence_bounds (p ^ m) - single_finsupp_probabilistic_independence_bounds 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (monomial_basis_repr p m).symm (single_finsupp_probabilistic_independence_bounds 0) = 1 := by rw [← monomial_basis_image_of_X_pow, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (monomial_basis_repr p m).symm (single_finsupp_probabilistic_independence_bounds (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← monomial_basis_image_of_X_pow, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := exists_lift_in_ideal_power X (m + 1) X_pow_p_pow_m_minus_one_in_ideal_power
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.step_indicator_diff_orthogonal_pair_lattice_steps {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (single_mem_supported_2 (by simp)) (single_mem_supported_2 (by simp))⟩) fun v ratio_le_sum_cross => ?_
  obtain ⟨ratio_le_sum_cross, hs⟩ := ratio_le_sum_cross
  rw [supported_submodule_module_map_teichmuller, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := eval_one_zero_in_ideal_power (sub _ ratio_le_sum_cross)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem equivariant_zeta_structure.finsupp_single_eval_eq_one_module_map_teichmuller {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 1) : X.divisibility_condition_algebra (Finsupp.single a 1) (card_product_bound_T v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.divisibility_condition_algebra (Finsupp.single (p ^ m) 1) (card_product_bound_T (single_finsupp_probabilistic_independence_bounds (p ^ m) - single_finsupp_probabilistic_independence_bounds 0)) := by
    refine .approx_scalar_family m ((nat_cast_submodule_expression_equality X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact single_mem_supported_2 (by simp)
    · exact single_mem_supported_2 (by simp [hq.symm])
  let f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
    (Finsupp.lapply (p ^ m)).smulRight (single_finsupp_probabilistic_independence_bounds a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have f_decomposition : ∀ u, f u = u (p ^ m) • single_finsupp_probabilistic_independence_bounds a - u 0 • v.erase a := fun _ => rfl
  have hf : lie_algebra_compatibility f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [f_decomposition]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using single_mem_supported_2 (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine mem_supported_iff.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra kernel_nonzero
        exact hl' (by simp [hl, kernel_nonzero])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (single_finsupp_probabilistic_independence_bounds (p ^ m) - single_finsupp_probabilistic_independence_bounds 0) = v := by
    rw [f_decomposition]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((SubmoduleExpression.weight_diagonalizable_of_aux (Submodule.fg_span_singleton _) h₁).map hf).weight_diagonalizable_elim
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end entropy_decomposition_determinant.module_map_teichmuller
