import Proofs.flatten_multivariate_poly

set_option autoImplicit false
noncomputable section
open MvPolynomial derivation_frame_existence Set
namespace ideal_saturation_main_theorems.E.linear_forms_and_integrality_conditions
variable {s N d c : ℕ} {A B J : Type} [CommRing A] [CommRing B]
theorem det_of_subfield_matrix {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] (I : Ideal A) (w : n → κ → A) (v : κ → n → A) (h : ∀ ι : n → κ, (Matrix.of fun a => v (ι a)).det ∈ I) :
    (Matrix.of fun a b => ∑ β, w a β * v β b).det ∈ I := by
  have e : (Matrix.of fun a b => ∑ β, w a β * v β b).det = (Matrix.detRowAlternating (n := n) (R := A)).toMultilinearMap fun a => ∑ β, w a β • v β :=
    congrArg Matrix.det (Matrix.ext fun a b => (Finset.sum_apply b _ fun β => w a β • v β).symm)
  rw [e, MultilinearMap.map_sum]
  refine sum_mem fun ι _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact I.mul_mem_left _ (h ι)
def fin_prod_equiv_pair (F : approximate_eigen_valuation s N A) (z : tree_node_tree_pullback_submodule s N → A) : exponential_map_posdef N A := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F
def sign_of_bool (c : ℕ) (G : J → exponential_map_posdef N A) : J ⊕ (Fin c → J) × (Fin c → Fin N) → exponential_map_posdef N A := Sum.elim G fun u => det_update_col_def G u.1 u.2
def commute_with_ring_hom (F : approximate_eigen_valuation s N A) (r : Fin N × Fin N) : approximate_eigen_valuation s N A := ∑ l, X (l, r.2) * pderiv (l, r.1) F
theorem aeval_substitution_in_span {F : approximate_eigen_valuation s N A} (h : support_bounded_by_degree_ideal_saturation_main_theorems d F) (z : tree_node_tree_pullback_submodule s N → A) : fin_prod_equiv_pair F z ∈ Submodule.span A (range (logHeight_sum_bound d F)) := by
  have e : ∀ F : approximate_eigen_valuation s N A, fin_prod_equiv_pair F z = eval (fun q => C (z (q.1.succ, q.2))) (uniform_bounded_choice.weighted_root_sum F) := fun F => by
    unfold fin_prod_equiv_pair
    induction F using MvPolynomial.induction_on with
    | C a => simp [uniform_bounded_choice.flatten_maps_constant_to_constant]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p q hp =>
      obtain ⟨l, i⟩ := q
      simp only [map_mul, hp]
      refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [uniform_bounded_choice.flatten_maps_zero_variable_to_constant, uniform_bounded_choice.is_order_1_smooth]
  rw [e, eval_eq']
  refine sum_mem fun β _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [mul_comm, C_mul']
  exact Submodule.smul_mem _ _ (uniform_bounded_choice.card_product_bound_T (uniform_bounded_choice.hom h) (AlgHom.id _ _) β)
variable (ψ : A →+* B)
theorem map_commutes_with_construction_polynomial_map_commutes_and_substitution (F : approximate_eigen_valuation s N A) (z : tree_node_tree_pullback_submodule s N → A) : map ψ (fin_prod_equiv_pair F z) = fin_prod_equiv_pair (map ψ F) (ψ ∘ z) := by
  unfold fin_prod_equiv_pair
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp => simp only [map_mul, hp, map_X, aeval_X, apply_ite (map ψ), map_C, Function.comp_apply]
theorem map_commutes_with_multivariate_construction (G : J → exponential_map_posdef N A) (u : J ⊕ (Fin c → J) × (Fin c → Fin N)) : map ψ (sign_of_bool c G u) = sign_of_bool c (fun j => map ψ (G j)) u := by
  obtain u | u := u
  · rfl
  · exact (RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun _ _ => pderiv_map.symm))
theorem eval_commutes_with_map_polynomial_map_commutes_and_substitution (F : approximate_eigen_valuation s N A) (z : tree_node_tree_pullback_submodule s N → A) (r : Fin N × Fin N) : eval (ψ ∘ z) (commute_with_ring_hom (map ψ F) r) = ψ (eval z (commute_with_ring_hom F r)) := by
  rw [show commute_with_ring_hom (map ψ F) r = map ψ (commute_with_ring_hom F r) by simp only [commute_with_ring_hom, map_sum, map_mul, map_X, pderiv_map], eval_map, eval₂_comp]
variable [Fintype J] {F : approximate_eigen_valuation s N A} {z : J → tree_node_tree_pullback_submodule s N → A} {m : Fin N × Fin N → J → A}
theorem matrix_inverse_iff_entrywise_inverse : (∀ (Y : Matrix (Fin N) (Fin N) A) u, ∑ t, m u t * eval (z t) (matrix_differential_operator_ideal_saturation_main_theorems Y F) = Y u.1 u.2) ↔ ∀ u r, ∑ t, m u t * eval (z t) (commute_with_ring_hom F r) = if u = r then 1 else 0 := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) A, matrix_differential_operator_ideal_saturation_main_theorems Y F = ∑ r : Fin N × Fin N, C (Y r.1 r.2) * commute_with_ring_hom F r := fun Y => by
    simp only [matrix_differential_operator_ideal_saturation_main_theorems, commute_with_ring_hom, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_mul, eval_C]
  refine ⟨fun h u r => ?_, fun h Y u => ?_⟩
  · simpa using h (fun i j => if (i, j) = r then 1 else 0) u
  · simp only [Finset.mul_sum, mul_left_comm (m u _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h]
theorem map_preserves_inverse_condition (u r : Fin N × Fin N) : (∑ t, ψ (m u t) * eval (ψ ∘ z t) (commute_with_ring_hom (map ψ F) r) = if u = r then 1 else 0) ↔ ψ (∑ t, m u t * eval (z t) (commute_with_ring_hom F r)) = ψ (if u = r then 1 else 0) := by
  simp only [eval_commutes_with_map_polynomial_map_commutes_and_substitution, map_sum, map_mul, apply_ite ψ, map_one, map_zero]
theorem sigma_iff_under_map (l : Fin N) (e : ℕ) (q : J ⊕ (Fin c → J) × (Fin c → Fin N) → exponential_map_posdef N A) : X l ^ e = ∑ j, map ψ (q j) * sign_of_bool c (fun t => fin_prod_equiv_pair (map ψ F) (ψ ∘ z t)) j ↔
    map ψ (X l ^ e) = map ψ (∑ j, q j * sign_of_bool c (fun t => fin_prod_equiv_pair F (z t)) j) := by
  simp only [map_pow, map_X, map_sum, map_mul, map_commutes_with_multivariate_construction, map_commutes_with_construction_polynomial_map_commutes_and_substitution]
theorem lifts_to_property (h : support_bounded_by_degree_ideal_saturation_main_theorems d F) {e : ℕ} (H : ∀ l, ∃ q : _ → exponential_map_posdef N A, X l ^ e = ∑ j, q j * sign_of_bool c (fun t => fin_prod_equiv_pair F (z t)) j) : frobenius_energy_measure c (logHeight_sum_bound d F) := fun k _ φ x o => by
  by_contra! n
  obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
  obtain ⟨q, H⟩ := H l
  choose w hw using fun t => (Submodule.mem_span_range_iff_exists_fun A).1 (aeval_substitution_in_span h (z t))
  have : X l ^ e ∈ RingHom.ker (eval₂Hom φ x) := H ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (by
    obtain t | u := j
    · exact o.2 _ (Submodule.span_le_restrictScalars A _ _ (aeval_substitution_in_span h (z t)))
    · have := det_of_subfield_matrix (RingHom.ker (eval₂Hom φ x)) (fun a β => C (w (u.1 a) β)) (fun β b => pderiv (u.2 b) (logHeight_sum_bound d F β)) fun ι => n ι u.2
      simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
      exact this)
  rw [RingHom.mem_ker, map_pow, eval₂Hom_X'] at this
  exact pow_ne_zero e xl this
theorem mem_and_inv_mem_implies_reduction_nonzero [IsLocalRing A] (H : ∀ u r, ∑ t, m u t * eval (z t) (commute_with_ring_hom F r) = if u = r then 1 else 0) : ∃ I, IsUnit (jacobian_coefficient_matrix I F).det := by
  classical
  by_contra! n
  let S := Finset.univ.biUnion fun r => (commute_with_ring_hom F r).support
  have := det_of_subfield_matrix (IsLocalRing.maximalIdeal A) (fun u (α : S) => ∑ t, m u t * ∏ i, z t i ^ α.1 i) (fun α r => (commute_with_ring_hom F r).coeff α.1) fun ι => n fun u => ι u
  refine this (Eq.subst (motive := IsUnit) (Matrix.det_one.symm.trans (congrArg Matrix.det (Matrix.ext fun u r => (H u r).symm.trans ?_))) isUnit_one)
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, eval_eq', Finset.sum_coe_sort S fun α => (∏ i, z t i ^ α i) * (commute_with_ring_hom F r).coeff α,
    Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r => (commute_with_ring_hom F r).support) (Finset.mem_univ r)) fun α _ q => by rw [notMem_support_iff.1 q, zero_mul]]
  simp only [mul_comm]
  rfl
omit [Fintype J] in
theorem zmod_matrix_is_integer_lift {P : MvPolynomial J B} (h : ∀ α, P.coeff α ∈ range ψ) : ∃ Q, map ψ Q = P := by
  choose a ha using h
  exact ⟨∑ α ∈ P.support, monomial α (a α), by simp only [map_sum, map_monomial, ha, ← P.as_sum]⟩
end ideal_saturation_main_theorems.E.linear_forms_and_integrality_conditions
