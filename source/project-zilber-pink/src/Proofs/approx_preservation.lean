import Proofs.growth_function_iteration
import Proofs.matrix_factorization_prop
import Proofs.ackermann_growth_bounds
import Proofs.real_matrix_complex_embedding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.approximation_preservation_maps
open almost_complex_lattice_automorphic Matrix Finset MvPolynomial fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
open almost_complex_lattice_automorphic.LT.M (normal_basis_data Q map_eq_on_E aeval_eigenvalue_map)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem preserved_under_complex_map (f : A →+* A') {P : MvPolynomial σ A} (h : analytic_path_structure R P) : analytic_path_structure R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ algebraic_element_preserved_forward f (h.2 w)⟩
theorem injective_map_reflects (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : analytic_path_structure R (map f P)) : analytic_path_structure R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => height_of_map_injective f i (coeff_map f P w ▸ h.2 w)⟩
def matrix_mv_polynomial_entries (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, analytic_path_structure R (M i j)
theorem map_preserves_matrix (s : fixed_weight_structure) {M : Matrix τ υ ℂ} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) : theta_function_properties_trace_identities_and_valuation_bounds R (M.map s) := fun i j => algebraic_element_preserved_forward s.toRingHom (h i j)
theorem diagonal_matrix_approximation_preservation_maps [DecidableEq ι] (b : growth_param_conditions R) {v : ι → A} (h : vector_weight_support R v) : theta_function_properties_trace_identities_and_valuation_bounds R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)]
theorem integral_i (b : growth_param_conditions R) : vanishing_ideal_cone_geometry R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (k_leq_R_bound b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (k_leq_R_bound b (k := 2))), by simp⟩
theorem trivial_conjunction_from_prop {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : fast_growing_structure F) (b₀ : growth_param_conditions R)
include g₀ b₀
theorem product_bound_by_F {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (gl_scaling_invariance.filter_mul_step b₀ (j := 0) p q).trans (a_k_r_le_f_r_small_k g₀ R)
theorem matrix_product_preserves [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : matrix_mv_polynomial_entries R M) (v : matrix_mv_polynomial_entries R N) : matrix_mv_polynomial_entries (F R) (M * N) := fun i j =>
  mv_poly_height_bound_mono (valuation_finsum (c.trans (R_le_iterated_F 8 R)) fun k _ => mv_poly_height_bound_mul d (u i k) (v k j) (k_leq_R_bound b₀)) (iterate_le_f_r g₀ b₀ (k := 12))
theorem strong_pred_sub {M N : Matrix τ υ A} (u : theta_function_properties_trace_identities_and_valuation_bounds R M) (v : theta_function_properties_trace_identities_and_valuation_bounds R N) : theta_function_properties_trace_identities_and_valuation_bounds (F R) (M - N) := fun i j => height_sub_basis_existence_decomposition g₀ b₀ (u i j) (v i j)
theorem integer_power {x : ℂ} (h : vanishing_ideal_cone_geometry R x) {k : ℤ} (l : |k| ≤ R) : vanishing_ideal_cone_geometry (F R) (x ^ k) := by
  have p : vanishing_ideal_cone_geometry (F R) (x ^ k.natAbs) := by
    simpa using height_finset_prod_basis_existence_decomposition g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact property_preserved_under_inverse p
variable (ln : bounded_coefficient_growth F)
include ln
theorem relation_B_unique [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : theta_function_properties_trace_identities_and_valuation_bounds R M) (v : vector_weight_support R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : vector_weight_support (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem vector_via_linear_maps [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, theta_function_properties_trace_identities_and_valuation_bounds R (T (Pi.single j 1))) → theta_function_properties_trace_identities_and_valuation_bounds R (T x) → T y = 0) → y = 0) : vector_weight_support (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, vanishing_ideal_cone_geometry R (l (Pi.single j 1))) ∧ vanishing_ideal_cone_geometry R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact relation_B_unique g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem t_pow_r_eq {L : structure_alt_jac n} (s : bounded_by_s_class R L) {ρ : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (vec_2 n ℂ), (∀ u, vector_weight_support R u → theta_function_properties_trace_identities_and_valuation_bounds R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    theta_function_properties_trace_identities_and_valuation_bounds (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have submatrix_reindex : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have real_span_lie : ∀ a j v, vector_weight_support (F^[a] R) v → theta_function_properties_trace_identities_and_valuation_bounds (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    height_dot_product g₀ (iterate_preserves_bound g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => sup_norm_single_one (iterate_preserves_bound g₀ b a) j _
  refine fun p q => vector_via_linear_maps g₀ (iterate_preserves_bound g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (product_bound_by_F g₀ (f_preserves_bound g₀ b) (s.2.1.trans (r_le_f_r g₀ R)) (product_bound_by_F g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 double_submodule_via_product => ⟨h (r.flip u)
    (fun j => (real_span_lie 0 j u u1).mono (up g₀ R 1 4)) (show theta_function_properties_trace_identities_and_valuation_bounds _ (r _ u) from submatrix_reindex.symm ▸ double_submodule_via_product.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (r_le_f_r g₀ R)
    have v := fun j => real_span_lie 0 j _ (sup_norm_single_one b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => strong_pred_sub g₀ (iterate_preserves_bound g₀ b 3) (real_span_lie 2 j _ (adjoint_vec_mult_double_integrality g₀ s u1 (sup_norm_single_one b k))) (strong_pred_sub g₀ (iterate_preserves_bound g₀ b 2)
        (strong_pred_mul_left g₀ (f_preserves_bound g₀ b) c (double_submodule_via_product.mono (r_le_f_r g₀ R)) (v j)) (strong_pred_mul_left g₀ (f_preserves_bound g₀ b) c (v j) (double_submodule_via_product.mono (r_le_f_r g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, submatrix_reindex, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (iterate_preserves_bound g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : filtration_structure_filtration_weight_decomposition} {K : normal_basis_data E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.period_domain_seminorm_axiom_bundle β γ K) (cm : m ≤ R) (sβ : theta_function_properties_trace_identities_and_valuation_bounds R β)
include f cm sβ
omit ci in
theorem main_matrix_factorization_conclusion {c : Matrix (Fin m) υ ℂ} (h : ∀ t, theta_function_properties_trace_identities_and_valuation_bounds R (β.map (K.s t) * c)) : theta_function_properties_trace_identities_and_valuation_bounds (F R) c := fun i q =>
  relation_B_unique g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => map_preserves_matrix _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem scale_integer_matrix {X : fixed_weight_structure → Matrix ι ι ℂ} {c : sq_matrix m ℂ} (q : Q β X c) (s : ∀ σ, theta_function_properties_trace_identities_and_valuation_bounds R (X σ)) : theta_function_properties_trace_identities_and_valuation_bounds (F (F R)) c :=
  main_matrix_factorization_conclusion g₀ (f_preserves_bound g₀ b₀) ln f (cm.trans (r_le_f_r g₀ R)) (sβ.mono (r_le_f_r g₀ R)) fun t => (q (K.s t)).symm ▸ strong_pred_mul_left g₀ b₀ ci (s _) (map_preserves_matrix _ sβ)
theorem rational_vector_intertwining {X : Matrix ι ι ℂ} {c : sq_matrix m ℚ} (s : theta_function_properties_trace_identities_and_valuation_bounds R X) (e : β * map_ofReal_formula c = X * β) : neighborhood_structure (F (F R)) c := fun i j =>
  height_of_map_injective (Rat.castHom ℂ) Rat.cast_injective (scale_integer_matrix g₀ b₀ ln ci f cm sβ (Q.proportional_entries_from e) (fun σ => map_preserves_matrix σ s) i j)
omit ci in
theorem indicator_nnreal_module_map_teichmuller : theta_function_properties_trace_identities_and_valuation_bounds (F R) γ := fun i j => (K.block_to_move_alt (.refl ℂ)).elim fun u _ => height_of_map_injective (K.s u).toRingHom (K.s u).injective
  (main_matrix_factorization_conclusion g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.f_preserves_bound]; split_ifs; exacts [diagonal_matrix_approximation_preservation_maps b₀ fun _ => limit_coordinate_one b₀, fun _ _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem K_d_leq_m [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.one_2, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem existence_of_rational_polynomial_solution (h_gamma_bound_2 : theta_function_properties_trace_identities_and_valuation_bounds R γ) (cd : K.d ≤ R) {h_val_order : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (h_disjoint_sum : ∀ p q, spectral_gap_data R (h_val_order p q)) :
    ∃ Ψ : sq_matrix m (MvPolynomial (Fin m × Fin m) ℚ), matrix_mv_polynomial_entries (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => h_val_order.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.graded_alg_hom_iterated p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.entropy_bound_m p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.rational_polynomial_sum_decomposition ((c * h_val_order.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := product_bound_by_F g₀ b₀ cm cm
    have z : ∀ {y : E}, vanishing_ideal_cone_geometry R (y : ℂ) → analytic_path_structure (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      constant_polynomial_valuation (denominator_monotone (height_of_map_injective (algebraMap E ℂ) Subtype.val_injective a) (r_le_f_r g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : matrix_mv_polynomial_entries (F^[3] R) (b * x * c) := matrix_product_preserves g₀ (iterate_preserves_bound g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (matrix_product_preserves g₀ (f_preserves_bound g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => variable_satisfies (k_leq_R_bound (f_preserves_bound g₀ b₀)) _) fun _ _ => mv_poly_height_bound_mono (z (h_gamma_bound_2 _ _)) (l1 2 one_le_two)
    have s2 : matrix_mv_polynomial_entries (F^[4] R) (h_val_order.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact mv_poly_height_bound_mono (valuation_bind (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((product_bound_by_F g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (k_leq_R_bound (iterate_preserves_bound g₀ b₀ 3)) (fun i => s1 i.1 i.2) (mv_poly_height_bound_mono (preserved_under_complex_map _ ⟨(h_disjoint_sum u v).1, fun w =>
          alpha_k_is_integer (K := ℤ) ((h_disjoint_sum u v).2 w) (k_leq_R_bound b₀)⟩) (l 3))) (iterate_le_f_r g₀ (iterate_preserves_bound g₀ b₀ 3))
    have cancellation_mod_three : matrix_mv_polynomial_entries (F^[6] R) (c * h_val_order.map (aeval fun i => (b * x * c) i.1 i.2) * b) := matrix_product_preserves g₀ (iterate_preserves_bound g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (matrix_product_preserves g₀ (iterate_preserves_bound g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => mv_poly_height_bound_mono (z (h_gamma_bound_2 _ _)) (l1 4 (by omega))) s2) fun _ _ => mv_poly_height_bound_mono (z (sβ _ _)) (l1 5 (by omega))
    refine injective_map_reflects (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * h_val_order.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact mv_poly_height_bound_mono (valuation_finsum ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => preserved_under_complex_map _ (cancellation_mod_three p q)) (iterate_le_f_r g₀ (iterate_preserves_bound g₀ b₀ 6))
  convert f.ex (X := fun σ => h_val_order.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.fromBlocks_2 k σ, f.fromBlocks_2 k τ, map_eq_on_E f.graded_alg_hom_iterated e, map_eq_on_E f.entropy_bound_m e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.fromBlocks_2 k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (h_val_order.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = h_val_order.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => aeval_eigenvalue_map θ _ (h_val_order p q)]
omit g₀ b₀ ci f cm sβ
theorem integrality_conditions_main (h : separable_property F G) (ln : bounded_coefficient_growth F) : pair_to_lie_eval G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, h_vanishing_height⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have subspace_family_trivial : theta_function_properties_trace_identities_and_valuation_bounds R (matrix_factorization_inductive.trace_sequence U) := diagonal_matrix_approximation_preservation_maps b fun p => by
      split_ifs
      exacts [by simpa using alpha_k_is_integer (K := ℂ) (c := -1) (by simpa using k_leq_R_bound b (k := 1)) (k_leq_R_bound b), limit_coordinate_one b]
    have tt : matrix_factorization_inductive.trace_sequence U * matrix_factorization_inductive.trace_sequence U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (iterate_preserves_bound g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => denominator_monotone (h_vanishing_height j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = map_ofReal_formula t *ᵥ Pi.single k 1 from (mulVec_single_one (map_ofReal_formula t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact strong_pred_mul_left g (f_preserves_bound g b) (ci.trans (r_le_f_r g R)) (strong_pred_mul_left g b ci subspace_family_trivial (h_vanishing_height k)) (subspace_family_trivial.mono (r_le_f_r g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ denominator_monotone (v i) (h.iterate_le_g_r R 3)
  obtain ⟨K, γ, _, _, k⟩ := matrix_factorization_inductive.S.main_structure_holds M
  exact theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 2) (rational_vector_intertwining g b ln ci k.f cm sβ s e)

end fast_growing_bounds_algebraic.basis_existence_decomposition.approximation_preservation_maps
