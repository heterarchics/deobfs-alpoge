import Proofs.finsupp_weight_bound
import Proofs.witt_vector_valuation_rename
import Proofs.witt_vector_variables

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

theorem witt_vector_frobenius_zero (l : Fin 3) : weight_component_at_level p m l (basis_vector_two m) = 0 := by
  simp [weight_component_at_level, basis_vector_two]

theorem basis_vectors_distinct : canonical_index_one_zero m ≠ basis_vector_two m := by
  intro h
  have := congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => v.1.1) h
  simp [canonical_index_one_zero, basis_vector_two] at this

theorem lift_preserves_weight_components (l : Fin 3) (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    Finsupp.weight (weight_component_at_level p m l) (lift p m a) = Finsupp.weight (weight_component_at_level p m l) a := by
  simp [lift_explicit_formula, Finsupp.weight_single, weight_component_at_first_basis_vanishes, witt_vector_frobenius_zero]

theorem lift_p_m_injective : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (basis_vector_two m) (Finsupp.weight (weight_component_at_level p m 2) b) -
      Finsupp.single (canonical_index_one_zero m) (Finsupp.weight (weight_component_at_level p m 1) b)) ?_
  intro a
  simp only [lift_preserves_weight_components]
  rw [lift_explicit_formula, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def frobenius_alg_hom : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem map_monomial_eq_monomial_lift (a : grid_index_type (const_fin_fun 3 (m + 1))) (c : K) :
    frobenius_alg_hom p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single

theorem map_coeff_eq_coeff (F : computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    (frobenius_alg_hom p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [map_monomial_eq_monomial_lift, coeff_monomial, coeff_monomial]
    simp only [(lift_p_m_injective p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem frobenius_alg_hom_X (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : frobenius_alg_hom p m K (X v) =
    X v * X (canonical_index_one_zero m) ^ weight_component_at_level p m 1 v * X (basis_vector_two m) ^ weight_component_at_level p m 2 v := by
  rw [X, map_monomial_eq_monomial_lift, lift_explicit_formula, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem coeff_of_witt_poly {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (teichm_ller_lift p dep K l).coeff j =
      (if h : j < dep l then X (σ := tree_node_tree_pullback_submodule dep) ⟨(l, j), h⟩ else 0 : computable_with_exp_bound K dep) := rfl

end Lift

section Weight
variable (p m : ℕ)

theorem finsupp_weight_subtract_at_point {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ)
    (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a =
      (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def modified_weight_function_witt_vector_frobenius_weight_lattice : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) → ℤ := fun v =>
  (weight_component_at_level p m 1 v : ℤ) - if v = canonical_index_one_zero m then 1 else 0

theorem modified_weight_eval (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) :
    modified_weight_function_witt_vector_frobenius_weight_lattice p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have boolean_component_weight : v = canonical_index_one_zero m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [modified_weight_function_witt_vector_frobenius_weight_lattice, weight_component_at_level, boolean_component_weight]
  split_ifs <;> simp_all

theorem lift_weight_eq_neg_degree (a : grid_index_type (const_fin_fun 3 (m + 1))) :
    Finsupp.weight (modified_weight_function_witt_vector_frobenius_weight_lattice p m) (lift p m a) = -(a (canonical_index_one_zero m) : ℤ) := by
  unfold modified_weight_function_witt_vector_frobenius_weight_lattice
  rw [finsupp_weight_subtract_at_point, lift_preserves_weight_components, lift_explicit_formula]
  simp [(basis_vectors_distinct m).symm]

def zero_pair : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def modified_weight (e : ℕ) : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = zero_pair m then (e + 1 : ℤ) else 0

theorem weight_function_two_eval (e : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    modified_weight p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have boolean_component_weight : v = zero_pair m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [modified_weight, boolean_component_weight]
  split_ifs <;> simp_all

theorem modified_weight_sum (e : ℕ) (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    Finsupp.weight (modified_weight p m e) a = (level_weight p a 0 : ℤ) - a (zero_pair m) * (e + 1) := by
  unfold modified_weight
  rw [finsupp_weight_subtract_at_point]
  rfl

end Weight

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem map_witt_poly_eq_teichmuller_times_coeff (l : Fin 3) (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)))
    (boolean_component_weight : v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX : ∀ j (hj : j < m + 1), frobenius_alg_hom p m K (X (variable_filtration_witt_coefficient.mk_variable l j hj)) =
      X v ^ (if j = 0 then 0 else p ^ j) * X (variable_filtration_witt_coefficient.mk_variable l j hj)) :
    WittVector.map (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K l) =
      WittVector.teichmuller p (X v) * valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, valuation_weight_filtration.teichmuller_times_witt_coeff]
  simp only [coeff_of_witt_poly, valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst boolean_component_weight
      simp [variable_filtration_witt_coefficient.mk_variable]
    · simp [variable_filtration_witt_coefficient.mk_variable, hj.ne']
  · simp [h, show j ≠ 0 by omega]

theorem map_witt_poly_index_one_teichmuller :
    WittVector.map (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (canonical_index_one_zero m)) * valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff :=
  map_witt_poly_eq_teichmuller_times_coeff p m K 1 (canonical_index_one_zero m) rfl fun j hj => by
    rw [frobenius_alg_hom_X]
    split_ifs with h0 <;> simp [weight_component_at_level, variable_filtration_witt_coefficient.mk_variable, h0, canonical_index_one_zero, mul_comm]

theorem map_witt_poly_index_two_teichmuller :
    WittVector.map (frobenius_alg_hom p m K : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (basis_vector_two m)) *
        valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff :=
  map_witt_poly_eq_teichmuller_times_coeff p m K 2 (basis_vector_two m) rfl fun j hj => by
    rw [frobenius_alg_hom_X]
    split_ifs with h0 <;> simp [weight_component_at_level, variable_filtration_witt_coefficient.mk_variable, h0, basis_vector_two, mul_comm]

def witt_frobenius_coefficient (f : ℕ) : WittVector p (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) :=
  valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff *
    valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff ^ f

def witt_polynomial_eval_map (e f : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (canonical_index_one_zero m) ^ e * X (basis_vector_two m) else (witt_frobenius_coefficient p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem teichmuller_product_coeff_zero (f : ℕ) : (witt_frobenius_coefficient p m K f).coeff 0 = 1 := by
  simp [witt_frobenius_coefficient, WittVector.mul_coeff_zero, valuation_weight_filtration.witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, valuation_weight_filtration.unit_witt_vector]

theorem truncate_aeval_matches_coefficient (e f : ℕ) :
    WittVector.truncate (m + 1) (valuation_weight_filtration.unit_witt_vector p fun i =>
      aeval (witt_polynomial_eval_map p m K e f) ((teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (witt_frobenius_coefficient p m K f) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  · simp [valuation_weight_filtration.unit_witt_vector, teichmuller_product_coeff_zero]
  · simp only [valuation_weight_filtration.unit_witt_vector, WittVector.coeff_mk, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.ne', ite_false, coeff_of_witt_poly, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [witt_polynomial_eval_map, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.ne']

theorem teichmuller_truncation_identity_witt_vector_frobenius_weight_lattice [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (canonical_index_one_zero m)) *
      valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff) ^ e *
        (WittVector.teichmuller p (X (basis_vector_two m)) *
          valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (canonical_index_one_zero m) ^ e * X (basis_vector_two m)) *
        witt_frobenius_coefficient p m K f ^ e) := by
  set a := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (canonical_index_one_zero m) : computable_with_exp_bound K (const_fin_fun 3 (m + 1))))
  set b := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (basis_vector_two m) : computable_with_exp_bound K (const_fin_fun 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff)
  have hcoeff : (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by
    simp [valuation_weight_filtration.unit_witt_vector]
  have house_pow_le_pow_house : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [valuation_weight_filtration.witt_vector_truncation_pow.truncate_pow_mod_pow hcoeff, hef, ← valuation_weight_filtration.witt_vector_truncation_pow.truncate_pow_mod_pow hcoeff 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [house_pow_le_pow_house]
    _ = _ := by simp only [a, b, c, d, witt_frobenius_coefficient, map_mul, map_pow]; ring

private theorem alg_hom_commutes_with_witt_coeff {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (x : WittVector p R) (j : ℕ) :
    φ (x.coeff j) = (WittVector.map (φ : R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm

theorem frobenius_comp_factorization [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (frobenius_alg_hom p m K).comp (ev K _ (lifted_data_construction p K m e)) =
      (aeval (witt_polynomial_eval_map p m K e f)).comp (adjoin_subalgebra p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, adjoin_subalgebra, lifted_data_construction, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (witt_polynomial_eval_map p m K e f) ((teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff 0) =
        X (canonical_index_one_zero m) ^ e * X (basis_vector_two m) := by
      simp only [coeff_of_witt_poly, show 0 < const_fin_fun 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [witt_polynomial_eval_map]
    rw [alg_hom_commutes_with_witt_coeff, alg_hom_commutes_with_witt_coeff, map_mul, map_pow, map_witt_poly_index_one_teichmuller, map_witt_poly_index_two_teichmuller, map_mul, map_pow,
      WittVector.map_teichmuller, valuation_weight_filtration.map_ghostSeries_commute]
    refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 ?_ j hjm
    rw [teichmuller_truncation_identity_witt_vector_frobenius_weight_lattice p m K e f hef]
    simp only [RingHom.coe_coe, house_zero_eq_zero_house_function_and_theta_polynomials, map_mul, map_pow, truncate_aeval_matches_coefficient]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_of_witt_poly,
      show j < const_fin_fun 3 (m + 1) 0 from hjm, dite_true]
    refine (frobenius_alg_hom_X p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [weight_component_at_level, witt_polynomial_eval_map]

theorem witt_coefficient_is_unit (f : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)) 1 m (witt_frobenius_coefficient p m K f) := by
  have hu : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)) 1 m
      (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff) := fun j _ =>
    coeff_filtration_bound (dep := const_fin_fun 3 (m + 1)) 1 (c := fun j => 1 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj hj0 => by rw [modified_weight_eval p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu' : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)) 0 m
      (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2).coeff) := fun j _ =>
    coeff_filtration_bound (dep := const_fin_fun 3 (m + 1)) 2 (c := fun j => 0 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj _ => by rw [modified_weight_eval p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).approx_eq_gamma (by ring)

theorem eval_map_in_filtration (e f : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    witt_polynomial_eval_map p m K e f v ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)).F (modified_weight p m e v) := by
  rw [weight_function_two_eval]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)).mul
        (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow _ (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (modified_weight_function_witt_vector_frobenius_weight_lattice p m) (canonical_index_one_zero m)) e)
        (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (modified_weight_function_witt_vector_frobenius_weight_lattice p m) (basis_vector_two m))
      convert h using 2
      · rw [modified_weight_eval p m (canonical_index_one_zero m), modified_weight_eval p m (basis_vector_two m)]
        simp [h0, hj, canonical_index_one_zero, basis_vector_two]
      · simp [witt_polynomial_eval_map, h0, hj]
    · convert witt_coefficient_is_unit p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [witt_polynomial_eval_map, h0, hj]
  · convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (modified_weight_function_witt_vector_frobenius_weight_lattice p m)
      (⟨(0, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) using 2
    · rw [modified_weight_eval p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [witt_polynomial_eval_map, h0]

theorem aeval_preserves_negative_filtration (e f g : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (hQ : support_weight_condition p K m e g Q) :
    aeval (witt_polynomial_eval_map p m K e f) (adjoin_subalgebra p K m e Q) ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)).F (-(g : ℤ)) := by
  refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _) (fun c => ?_) (modified_weight p m e) _ _ _
    (fun v _ => eval_map_in_filtration p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using valuation_weight_filtration.constant_in_weight_filtration_zero (R := K) (modified_weight_function_witt_vector_frobenius_weight_lattice p m) c
  · have h := hQ a ha
    rw [modified_weight_sum, zero_pair]
    zify at h
    linarith

end Locus

end witt_vector_frobenius_weight_lattice

open witt_vector_frobenius_weight_lattice in
theorem polynomial_divisibility_main_result : polynomial_divisibility_from_condition := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := ev K _ (lifted_data_construction p K m e) Q
  have hmem : frobenius_alg_hom p m K F ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (modified_weight_function_witt_vector_frobenius_weight_lattice p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (frobenius_comp_factorization p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact aeval_preserves_negative_filtration p m K e f g Q hQ
  refine witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k fun a ha => ?_
  have hlift : lift p m a ∈ (frobenius_alg_hom p m K F).support := by
    rwa [mem_support_iff, map_coeff_eq_coeff, ← mem_support_iff]
  have h_inv_weight_sq := valuation_weight_filtration.weight_filtration_mem_iff.1 hmem _ hlift
  rw [lift_weight_eq_neg_degree] at h_inv_weight_sq
  omega

end bounded_height_framework.witt_vector_weighted_frobenius
