import Proofs.matrix_poly_differential_ops

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.etale_lifting
open MvPolynomial
variable {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin N) (Fin N) A) (F : approximate_eigen_valuation s N A)
theorem one_2 : matrix_substitution_polynomial 1 F = F := by
  have : (fun q => ∑ j, C ((1 : Matrix (Fin N) (Fin N) A) q.2 j) * X (q.1, j) : tree_node_tree_pullback_submodule s N → approximate_eigen_valuation s N A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [matrix_substitution_polynomial, this, aeval_X_left_apply]
theorem mul : matrix_substitution_polynomial h (matrix_substitution_polynomial g F) = matrix_substitution_polynomial (g * h) F := by
  rw [matrix_substitution_polynomial, matrix_substitution_polynomial, matrix_substitution_polynomial, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem lift_mv_poly (a : A) : matrix_substitution_polynomial g (C a * F) = C a * matrix_substitution_polynomial g F := by rw [matrix_substitution_polynomial, matrix_substitution_polynomial, map_mul, algHom_C, algebraMap_eq]
theorem mem_multidegree_iff_sum {α : tree_node_tree_pullback_submodule s N →₀ ℕ} : α ∈ column_degree_d_exponent_finset s N d ↔ ∀ l, ∑ i, α (l, i) = d := by
  rw [column_degree_d_exponent_finset, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  refine and_iff_right_of_imp fun e => ⟨?_, Finset.subset_univ _⟩
  rw [Fintype.sum_prod_type]
  simp [e]
def wt (l : Fin (s + 1)) (q : tree_node_tree_pullback_submodule s N) : ℕ := if q.1 = l then 1 else 0
theorem wt_eq (l : Fin (s + 1)) (α : tree_node_tree_pullback_submodule s N →₀ ℕ) : Finsupp.weight (wt l) α = ∑ i, α (l, i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype α (fun i c => c • wt l i) fun _ => zero_smul _ _, Fintype.sum_prod_type, Finset.sum_comm]
  simp [wt]
variable {F} in
theorem multidegree_iff_weighted_homogeneous : support_bounded_by_degree_ideal_saturation_main_theorems d F ↔ ∀ l, F.IsWeightedHomogeneous (wt l) d :=
  ⟨fun H l α n => (wt_eq l α).trans (mem_multidegree_iff_sum.1 (H (mem_support_iff.2 n)) l), fun H α n => mem_multidegree_iff_sum.2 fun l => (wt_eq l α).symm.trans (H l (mem_support_iff.1 n))⟩
variable {F} in
theorem step_integral (H : support_bounded_by_degree_ideal_saturation_main_theorems d F) : F.IsHomogeneous ((s + 1) * d) := fun α n => by
  have := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (H (mem_support_iff.2 n))).1).1
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one α).symm.trans ((Finsupp.degree_eq_sum α).trans this)
theorem hom (H : support_bounded_by_degree_ideal_saturation_main_theorems d F) : support_bounded_by_degree_ideal_saturation_main_theorems d (matrix_substitution_polynomial g F) := multidegree_iff_weighted_homogeneous.2 fun l => by
  rw [matrix_substitution_polynomial, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun α n => ?_
  rw [← multidegree_iff_weighted_homogeneous.1 H l (mem_support_iff.1 n), Finsupp.weight_apply]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun q _ => IsWeightedHomogeneous.pow
    (IsWeightedHomogeneous.sum _ _ (wt l q) fun j _ => IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X A (wt l) (q.1, j)) _) _) _
theorem scale_gl_by_unit (a : A) (H : F.IsHomogeneous d) : matrix_substitution_polynomial (a • g) F = C (a ^ d) * matrix_substitution_polynomial g F := by
  have e : ∀ q : tree_node_tree_pullback_submodule s N, ∑ j, C ((a • g) q.2 j) * X (q.1, j) = C a * ∑ j, C (g q.2 j) * (X (q.1, j) : approximate_eigen_valuation s N A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [matrix_substitution_polynomial, matrix_substitution_polynomial, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem euler_identity (H : F.IsHomogeneous d) : matrix_differential_operator_ideal_saturation_main_theorems 1 F = C (d : A) * F := by
  have := H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type, nsmul_eq_mul] at this
  rw [map_natCast, ← this, matrix_differential_operator_ideal_saturation_main_theorems]
  simp [Matrix.one_apply, apply_ite C]
theorem eval_tuple (x : column_degree_d_exponent_finset s N d → A) (α : column_degree_d_exponent_finset s N d) : (reconstruct_from_coefficients_ideal_saturation_main_theorems x).coeff α.1 = x α := by
  rw [reconstruct_from_coefficients_ideal_saturation_main_theorems, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right fun e => o (Subtype.ext e)]) (by simp), coeff_monomial, ite_eq_left rfl]
theorem coeff_lift_surjective (x : column_degree_d_exponent_finset s N d → A) : support_bounded_by_degree_ideal_saturation_main_theorems d (reconstruct_from_coefficients_ideal_saturation_main_theorems x) := fun α n => by_contra fun o => mem_support_iff.1 n (by
  rw [reconstruct_from_coefficients_ideal_saturation_main_theorems, coeff_sum]
  exact Finset.sum_eq_zero fun β _ => by rw [coeff_monomial, ite_eq_right fun e : β.1 = α => o (e ▸ β.2)])
theorem G_composition (H : support_bounded_by_degree_ideal_saturation_main_theorems d F) : reconstruct_from_coefficients_ideal_saturation_main_theorems (fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun α => by
  by_cases o : α ∈ column_degree_d_exponent_finset s N d
  · exact eval_tuple _ ⟨α, o⟩
  · have p : α ∉ (reconstruct_from_coefficients_ideal_saturation_main_theorems fun α : column_degree_d_exponent_finset s N d => F.coeff α.1).support := Finset.notMem_mono (coeff_lift_surjective fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) o
    have q : α ∉ F.support := Finset.notMem_mono H o
    rw [notMem_support_iff.1 p, notMem_support_iff.1 q]
theorem parametrized_family_existence {δ δ₀ : approximate_eigen_valuation s N A → approximate_eigen_valuation s N A} (y : tree_node_tree_pullback_submodule s N → approximate_eigen_valuation s N A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have e : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : approximate_eigen_valuation s N A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, e, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem braid_vector (l : Fin (s + 1)) (j : Fin N) : pderiv (l, j) (matrix_substitution_polynomial g F) = ∑ i, C (g i j) * matrix_substitution_polynomial g (pderiv (l, i) F) := by
  refine (parametrized_family_existence F (δ := pderiv (l, j)) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l' _ o => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg (· * matrix_substitution_polynomial g (pderiv (l, i) F)) (show pderiv (l, j) (∑ b, C (g i b) * X (l, b) : approximate_eigen_valuation s N A) = C (g i j) from ?_)
    rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.snd e), mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
  · rw [map_sum, Finset.sum_eq_zero fun b _ => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.fst e), mul_zero], zero_mul]
theorem map_subst_x (f : A →+* B) : map f (matrix_substitution_polynomial g F) = matrix_substitution_polynomial (g.map f) (map f F) := by
  rw [matrix_substitution_polynomial, matrix_substitution_polynomial, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem map_hessian_sum (f : A →+* B) : map f (matrix_differential_operator_ideal_saturation_main_theorems Y F) = matrix_differential_operator_ideal_saturation_main_theorems (Y.map f) (map f F) := by
  simp only [matrix_differential_operator_ideal_saturation_main_theorems, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem coeff_map_commute (f : A →+* B) (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) : jacobian_coefficient_matrix I (map f F) = (jacobian_coefficient_matrix I F).map f := Matrix.ext fun q r => by
  simp only [jacobian_coefficient_matrix, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_sum, map_mul, map_X, pderiv_map]
theorem eval2hom_coeff_map (f : A →+* B) (φ : MvPolynomial (tree_node_tree_pullback_submodule s N →₀ ℕ) ℤ) : coefficient_extraction_ring_hom (map f F) φ = f (coefficient_extraction_ring_hom F φ) := by
  rw [coefficient_extraction_ring_hom, coefficient_extraction_ring_hom, map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem co (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) (q : Fin N × Fin N) : (matrix_differential_operator_ideal_saturation_main_theorems Y F).coeff (I q) = ∑ r, jacobian_coefficient_matrix I F q r * Y r.1 r.2 := by
  simp only [matrix_differential_operator_ideal_saturation_main_theorems, jacobian_coefficient_matrix, Matrix.of_apply, Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _), Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
theorem sub_2 (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : tree_node_tree_pullback_submodule s N →₀ ℕ) : (matrix_substitution_polynomial g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := map_subst_x (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show matrix_substitution_polynomial g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_substitution_polynomial g F) = ∑ l, ∑ i, ∑ b, C ((g * Y) i b) * (X (l, b) * matrix_substitution_polynomial g (pderiv (l, i) F)) := Finset.sum_congr rfl fun l _ => by
  simp only [braid_vector, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X (l, b) * matrix_substitution_polynomial g (pderiv (l, i) F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
theorem mv_poly_add_coeff : matrix_substitution_polynomial g (matrix_differential_operator_ideal_saturation_main_theorems Y F) = ∑ l, ∑ i, ∑ b, C ((Y * g) i b) * (X (l, b) * matrix_substitution_polynomial g (pderiv (l, i) F)) := by
  simp only [matrix_substitution_polynomial, matrix_differential_operator_ideal_saturation_main_theorems, map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem commutator_N_d (α : tree_node_tree_pullback_submodule s N →₀ ℕ) : (derivation_coefficient_map_ideal_saturation_main_theorems D F).coeff α = D (F.coeff α) := by
  rw [derivation_coefficient_map_ideal_saturation_main_theorems, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, ite_eq_left rfl]
theorem completion_additive (p q : approximate_eigen_valuation s N A) (α : tree_node_tree_pullback_submodule s N →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem shift_deriv {Δ : approximate_eigen_valuation s N A → approximate_eigen_valuation s N A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (matrix_substitution_polynomial g F) = matrix_substitution_polynomial g (Δ F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * matrix_substitution_polynomial g (pderiv (l, i) F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [completion_additive, H, H, H, completion_additive, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [completion_additive, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have equiv_fin_to_finsupp : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (equiv_fin_to_finsupp _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := equiv_fin_to_finsupp 0
  refine (parametrized_family_existence F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [show Δ (∑ j, C (g i j) * X (l, j)) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
theorem all : polynomial_action_properties := fun _ _ _ _ F =>
  ⟨one_2 F, fun g h => mul g h F, fun a g => lift_mv_poly g F a, fun _ H => ⟨fun g => hom g F H, fun a g => scale_gl_by_unit g F a (step_integral H), euler_identity F (step_integral H), G_composition F H⟩, fun _ x => ⟨coeff_lift_surjective x, eval_tuple x⟩,
    fun _ _ f => ⟨fun g => map_subst_x g F f, fun Y => map_hessian_sum Y F f, coeff_map_commute F f, eval2hom_coeff_map F f, fun _ H => (support_map_subset f F).trans H⟩, fun Y => co Y F,
    fun g Y => by rw [ac, mv_poly_add_coeff, Units.inv_mul_cancel_right], fun S g => sub_2 g F S, fun _ _ _ D => ⟨commutator_N_d F D, fun _ H α n => H (mem_support_iff.2 fun e => mem_support_iff.1 n (by rw [commutator_N_d, e, map_zero])),
      fun g => shift_deriv g F D fun p => commutator_N_d p D, fun g => by rw [shift_deriv g.val F D fun p => commutator_N_d p D, ac, Units.mul_inv_cancel_left]; rfl⟩⟩
end ideal_saturation_main_theorems.etale_lifting
