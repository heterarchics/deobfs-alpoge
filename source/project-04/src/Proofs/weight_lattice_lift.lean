import Proofs.witt_frobenius_weighted

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

noncomputable section
namespace bounded_height_framework.witt_vector_weighted_frobenius
namespace witt_vector_frobenius_weight_lattice

section Lift
variable (p m : ℕ)

def basis_vector_two : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def weight_component_at_level (l : Fin 3) (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : grid_index_type (const_fin_fun 3 (m + 1)) →+ grid_index_type (const_fin_fun 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (canonical_index_one_zero m)).comp (Finsupp.weight (weight_component_at_level p m 1)) +
    (Finsupp.singleAddHom (basis_vector_two m)).comp (Finsupp.weight (weight_component_at_level p m 2))

theorem lift_explicit_formula (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    lift p m a = a + Finsupp.single (canonical_index_one_zero m) (Finsupp.weight (weight_component_at_level p m 1) a) +
      Finsupp.single (basis_vector_two m) (Finsupp.weight (weight_component_at_level p m 2) a) := rfl

theorem weight_component_at_first_basis_vanishes (l : Fin 3) : weight_component_at_level p m l (canonical_index_one_zero m) = 0 := by simp [weight_component_at_level, canonical_index_one_zero]

theorem weight_component_at_second_basis_vanishes (l : Fin 3) : weight_component_at_level p m l (basis_vector_two m) = 0 := by simp [weight_component_at_level, basis_vector_two]

theorem basis_vectors_distinct : canonical_index_one_zero m ≠ basis_vector_two m := by
  intro h
  have := congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => v.1.1) h
  simp [canonical_index_one_zero, basis_vector_two] at this

theorem lift_preserves_weight_components (l : Fin 3) (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    Finsupp.weight (weight_component_at_level p m l) (lift p m a) = Finsupp.weight (weight_component_at_level p m l) a := by
  simp [lift_explicit_formula, Finsupp.weight_single, weight_component_at_first_basis_vanishes, weight_component_at_second_basis_vanishes]

theorem lift_injective_product_matroid_lift : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b - Finsupp.single (basis_vector_two m)
    (Finsupp.weight (weight_component_at_level p m 2) b) - Finsupp.single (canonical_index_one_zero m) (Finsupp.weight (weight_component_at_level p m 1) b)) ?_
  intro a
  simp only [lift_preserves_weight_components]
  rw [lift_explicit_formula, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def frobenius_alg_hom : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem frobenius_alg_hom_monomial (a : grid_index_type (const_fin_fun 3 (m + 1))) (c : K) :
    frobenius_alg_hom p m K (monomial a c) = monomial (lift p m a) c := by
  simp [MvPolynomial, frobenius_alg_hom, monomial]

theorem frobenius_alg_hom_coeff (F : computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    (frobenius_alg_hom p m K F).coeff (lift p m a) = F.coeff a := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [frobenius_alg_hom_monomial, coeff_monomial, coeff_monomial]
    simp only [(lift_injective_product_matroid_lift p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem frobenius_alg_hom_X (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : frobenius_alg_hom p m K (X v) =
    X v * X (canonical_index_one_zero m) ^ weight_component_at_level p m 1 v * X (basis_vector_two m) ^ weight_component_at_level p m 2 v := by
  rw [X, frobenius_alg_hom_monomial, lift_explicit_formula, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

end Lift

section Witt
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem coeff_variable_eq_X {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (teichm_ller_lift p dep K l).coeff j = (if h : j < dep l then X (σ := tree_node_tree_pullback_submodule dep) ⟨(l, j), h⟩ else 0 : computable_with_exp_bound K dep) := rfl

theorem frobenius_ghost_zero : WittVector.map (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
    (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0) = teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0 := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, coeff_variable_eq_X]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    erw [frobenius_alg_hom_X]
    simp [weight_component_at_level]
  · simp [h]

theorem frobenius_ghost_one : WittVector.map (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
    (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (canonical_index_one_zero m)) * valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, valuation_weight_filtration.teichmuller_times_witt_coeff]
  simp only [coeff_variable_eq_X, valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [frobenius_alg_hom_X]
    simp [weight_component_at_level, canonical_index_one_zero]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [frobenius_alg_hom_X]
      simp [weight_component_at_level, hj.ne', mul_comm]
    · simp [h, hj.ne']

theorem frobenius_ghost_two : WittVector.map (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
    (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (basis_vector_two m)) * valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, valuation_weight_filtration.teichmuller_times_witt_coeff]
  simp only [coeff_variable_eq_X, valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [frobenius_alg_hom_X]
    simp [weight_component_at_level, basis_vector_two]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [frobenius_alg_hom_X]
      simp [weight_component_at_level, hj.ne', mul_comm]
    · simp [h, hj.ne']

end Witt

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

def teichmuller_product_def (f : ℕ) : WittVector p (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) :=
  valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff * valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff ^ f

def evaluation_element_def (e f : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) :=
  if v.1.1 = 0 then (if v.1.2 = 0 then X (canonical_index_one_zero m) ^ e * X (basis_vector_two m) else (teichmuller_product_def p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem teichmuller_product_coeff_zero (f : ℕ) : (teichmuller_product_def p m K f).coeff 0 = 1 := by
  simp [teichmuller_product_def, WittVector.mul_coeff_zero, valuation_weight_filtration.witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, valuation_weight_filtration.unit_witt_vector]

theorem truncate_aeval_ghost_eq (e f : ℕ) :
    WittVector.truncate (m + 1) (valuation_weight_filtration.unit_witt_vector p fun i =>
      aeval (evaluation_element_def p m K e f) ((teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (teichmuller_product_def p m K f) := by
  refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  · simp [valuation_weight_filtration.unit_witt_vector, teichmuller_product_coeff_zero]
  · have hasFDeriv_im_of_hasDerivAt : i < m + 1 := by omega
    simp only [valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.ne', ite_false, coeff_variable_eq_X, hasFDeriv_im_of_hasDerivAt, dite_true]
    erw [aeval_X]
    simp [evaluation_element_def, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.ne']

theorem teichmuller_power_truncate [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (canonical_index_one_zero m)) *
      valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff) ^ e * (WittVector.teichmuller p (X (basis_vector_two m)) *
        valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (canonical_index_one_zero m) ^ e * X (basis_vector_two m)) *
        teichmuller_product_def p m K f ^ e) := by
  set a := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (canonical_index_one_zero m) : computable_with_exp_bound K (const_fin_fun 3 (m + 1))))
  set b := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (basis_vector_two m) : computable_with_exp_bound K (const_fin_fun 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff)
  have h1 : (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by simp [valuation_weight_filtration.unit_witt_vector]
  have h2 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [valuation_weight_filtration.witt_vector_truncation_pow.truncate_pow_mod_pow h1, hef, ← valuation_weight_filtration.witt_vector_truncation_pow.truncate_pow_mod_pow h1 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [h2]
    _ = _ := by simp only [a, b, c, d, teichmuller_product_def, map_mul, map_pow]; ring

theorem frobenius_comp_eval_identity [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (frobenius_alg_hom p m K).comp (ev K _ (frobenius_twisted_vector p K m e)) =
      (aeval (evaluation_element_def p m K e f)).comp (invert_coordinate p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, invert_coordinate, frobenius_twisted_vector, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have e1 := WittVector.map_coeff (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2) j
    have e2 := WittVector.map_coeff ((aeval (evaluation_element_def p m K e f) : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 3 (m + 1))) :
      computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
      (WittVector.teichmuller p ((teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff 0) *
        valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff ^ e) j
    have h0 : aeval (evaluation_element_def p m K e f) ((teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff 0) = X (canonical_index_one_zero m) ^ e * X (basis_vector_two m) := by
      rw [coeff_variable_eq_X]
      simp only [show 0 < const_fin_fun 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      erw [aeval_X]
      simp [evaluation_element_def]
    simp only [RingHom.coe_coe] at e1 e2
    rw [← e1, ← e2, map_mul, map_pow, frobenius_ghost_one, frobenius_ghost_two, map_mul, map_pow, WittVector.map_teichmuller,
      valuation_weight_filtration.map_ghostSeries_commute]
    refine valuation_weight_filtration.witt_truncate_eq_iff.1 ?_ j (Nat.lt_succ_iff.mp hjm)
    rw [teichmuller_power_truncate p m K e f hef]
    simp only [RingHom.coe_coe, h0]
    simp only [map_mul, map_pow, truncate_aeval_ghost_eq]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_variable_eq_X]
    simp only [show j < const_fin_fun 3 (m + 1) 0 from hjm, dite_true]
    erw [frobenius_alg_hom_X, aeval_X]
    simp [weight_component_at_level, evaluation_element_def]

end Locus

section Weight
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem finsupp_weight_shift {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a = (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def degree_function_def_witt_vector_frobenius_weight_lattice : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) → ℤ := fun v => (weight_component_at_level p m 1 v : ℤ) - if v = canonical_index_one_zero m then 1 else 0

omit [Fact p.Prime] in
theorem val_weight_formula (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) :
    degree_function_def_witt_vector_frobenius_weight_lattice p m v = if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = canonical_index_one_zero m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [degree_function_def_witt_vector_frobenius_weight_lattice, weight_component_at_level, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem lift_weight_eq_neg_degree (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    Finsupp.weight (degree_function_def_witt_vector_frobenius_weight_lattice p m) (lift p m a) = -(a (canonical_index_one_zero m) : ℤ) := by
  unfold degree_function_def_witt_vector_frobenius_weight_lattice
  rw [finsupp_weight_shift, lift_preserves_weight_components, lift_explicit_formula]
  simp [(basis_vectors_distinct m).symm]

def zero_pair : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def modified_weight (e : ℕ) : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = zero_pair m then (e + 1 : ℤ) else 0

omit [Fact p.Prime] in
theorem modified_weight_formula (e : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    modified_weight p m e v = if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = zero_pair m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [modified_weight, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem modified_weight_sum (e : ℕ) (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    Finsupp.weight (modified_weight p m e) a = (predicate_closed_under_iterate p a 0 : ℤ) - a (zero_pair m) * (e + 1) := by
  unfold modified_weight
  rw [finsupp_weight_shift]
  rfl

theorem val_membership (f : ℕ) : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)) 1 m (teichmuller_product_def p m K f) := by
  have hA : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)) 1 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk, ite_true]
      exact valuation_weight_filtration.weight_filtration_monotone _ (by norm_num) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk, hj0.ne', ite_false, coeff_variable_eq_X,
        show j < const_fin_fun 3 (m + 1) 1 from hjm, dite_true]
      convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (degree_function_def_witt_vector_frobenius_weight_lattice p m) (⟨(1, j), hjm⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) using 2
      rw [val_weight_formula p m ⟨(1,        j), hjm⟩]
      simp [hj0.ne']
  have hB : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)) 0 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [valuation_weight_filtration.unit_witt_vector] using (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk, hj0.ne', ite_false, coeff_variable_eq_X,
        show j < const_fin_fun 3 (m + 1) 2 from hjm, dite_true]
      convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (degree_function_def_witt_vector_frobenius_weight_lattice p m) (⟨(2, j), hjm⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) using 2
      rw [val_weight_formula p m ⟨(2,        j), hjm⟩]
      simp
  exact (hA.mul (hB.pow f)).approx_eq_gamma (by ring)

theorem elem_in_filtration (e f : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    evaluation_element_def p m K e f v ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)).F (modified_weight p m e v) := by
  rw [modified_weight_formula]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)).mul
        (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow _ (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (degree_function_def_witt_vector_frobenius_weight_lattice p m) (canonical_index_one_zero m)) e)
        (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (degree_function_def_witt_vector_frobenius_weight_lattice p m) (basis_vector_two m))
      convert h using 2
      · rw [val_weight_formula p m (canonical_index_one_zero m), val_weight_formula p m (basis_vector_two m)]
        simp [h0, hj, canonical_index_one_zero, basis_vector_two]
      · simp [evaluation_element_def, h0, hj]
    · convert val_membership p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [evaluation_element_def, h0, hj]
  · convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (degree_function_def_witt_vector_frobenius_weight_lattice p m) (⟨(0, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) using 2
    · rw [val_weight_formula p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [evaluation_element_def, h0]

theorem aeval_in_negative_filtration (e f g : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (hQ : support_weight_condition p K m e g Q) :
    aeval (evaluation_element_def p m K e f) (invert_coordinate p K m e Q) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)).F (-(g : ℤ)) := by
  refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _) (fun c => ?_) (modified_weight p m e) _ _ _
    (fun v _ => elem_in_filtration p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using valuation_weight_filtration.constant_in_weight_filtration_zero (R := K) (degree_function_def_witt_vector_frobenius_weight_lattice p m) c
  · have h := hQ a ha
    rw [modified_weight_sum]
    change g + predicate_closed_under_iterate p a 0 ≤ (e + 1) * a (zero_pair m) at h
    zify at h
    linarith

end Weight

end witt_vector_frobenius_weight_lattice

open witt_vector_frobenius_weight_lattice in
theorem main_result_witt_vector_weighted_frobenius : polynomial_divisibility_from_condition := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hef : e * ((e : ZMod (p ^ m))⁻¹).val % p ^ m = 1 % p ^ m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one e hcop
  set F := ev K _ (frobenius_twisted_vector p K m e) Q with hF
  have hmem : frobenius_alg_hom p m K F ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (degree_function_def_witt_vector_frobenius_weight_lattice p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (frobenius_comp_eval_identity p m K e _ hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact aeval_in_negative_filtration p m K e _ g Q hQ
  have independent_on_Z : ∀ a ∈ F.support, g ≤ a (canonical_index_one_zero m) := by
    intro a ha
    have h1 : lift p m a ∈ (frobenius_alg_hom p m K F).support := by
      rw [mem_support_iff, frobenius_alg_hom_coeff]
      exact mem_support_iff.1 ha
    have h2 := (valuation_weight_filtration.weight_filtration_mem_iff.1 hmem) _ h1
    rw [lift_weight_eq_neg_degree] at h2
    omega
  rw [as_sum F]
  refine Finset.dvd_sum fun a ha => ⟨monomial (a - Finsupp.single (canonical_index_one_zero m) g) (F.coeff a), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (independent_on_Z a ha))]

end bounded_height_framework.witt_vector_weighted_frobenius
