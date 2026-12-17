import Proofs.adjoint_action_eigenvector

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound CoefficientData)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data)
open group_action_analytic_solution.polynomial_data_structure (X_subset_of_L)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n N : ℕ} {c : derivation_basis_structure μ n} {y : vec_2 D.n ℝ}
local notation "matrix_M_is_positive" => algebraMap ℂ (main_structure_frame_derivation_lift.M μ)

theorem one_point_case_split_teichmuller_lift_aggregation (cons_vector_def : frame_orthogonality_property) (r : c.structure_morphism y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ power_bound_property D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.vanishing_up_to_order_k y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite block_matrix_assembly
  have := Fintype.ofFinite s
  have ceil_t_pow := fun x => (((cons_vector_def D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((ceil_t_pow x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (card_le_two_pow_T ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (ceil_t_pow x).2 ((k x).1 h) _ _ (bound_iterated p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) block_matrix_assembly).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp block_matrix_assembly q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, k_leq_R_bound m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem lie_from_invertible_matrix {F : Type} [Field F] {s : Fin N → sq_matrix N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = ad_equivariance s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, ac_one]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, ad_antisymmetry_lie_algebra_adjoint_properties, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (ad_equivariance _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (property_N : almost_complex_lattice_automorphic.N.structural_axioms) (va : main_axiom_system) (cons_vector_def : frame_orthogonality_property) (submonoid_element_is_nonsingular : cross_domain_galois_bound) : adjoin_closure_property :=
    fun T D o m K μ ψ n a c x L span_of_algebra_map_image hc t_is_divisible_by_p embed_single_coord hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := t_is_divisible_by_p x embed_single_coord
  have hy := r.1
  have ring_int_embedding := (cons_vector_def D K μ n c).1
  have over_matrix_identity := fun y r => ((cons_vector_def D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := one_point_case_split_teichmuller_lift_aggregation cons_vector_def r rk k
  obtain ⟨X, hX⟩ := full_rank_right_inverse_exists rk
  obtain ⟨𝓔, h_empty⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.structure_morphism y → matrix_entrywise_approximation μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => h_empty ▸ ⟨row_entries_in_ideal r _ _ j, rfl⟩
  have scalar_coefficient_map : ∀ j, power_bound_property D ((1 - X * E₀ : sq_matrix D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : sq_matrix D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have submatrix_reindex : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => ring_int_embedding _ (scalar_coefficient_map j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := h_empty ▸ Matrix.ext fun i => congrFun (submatrix_reindex _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := full_rank_right_inverse_exists v1
    have := e0.mul hy ((matrix_entrywise_approximation.const hy X).mul hy (matrix_entrywise_approximation.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (matrix_entrywise_approximation.const hy X)).action_preserves_membership hy d
  have teichmuller_lift_one_teichmuller_lift_aggregation := (matrix_entrywise_approximation.const hy X).mul hy gi
  have one_le_y_x := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have y0_in_domain_X := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), submatrix_reindex]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at teichmuller_lift_one_teichmuller_lift_aggregation one_le_y_x y2
  generalize X * (V * X)⁻¹ = Y₀ at teichmuller_lift_one_teichmuller_lift_aggregation y0_in_domain_X
  have un : ∀ {p q : vec_2 s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, one_le_y_x, vecMul_one] using congrArg (· ᵥ* Y) h
  have representation_data_extension : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have closure_under_ops_3 : ∀ u e, ∃ ρ : vec_2 s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, g_at_base⟩, h⟩ := three_term_max_bound span_of_algebra_map_image hL (c.row u e ᵥ* Y) fun j =>
      ⟨(set_indicator_representation.dot_product hy (fun k => ⟨row_entries_in_ideal r u e k, rfl⟩) fun k => teichmuller_lift_one_teichmuller_lift_aggregation k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := automorphism_row_dot_product_identity (c := c) (group_element_matrix_unit_determinant γ) q fun b => (hc b).1 ▸ galois_fixes_psi_image span_of_algebra_map_image va p q (valuation_extension_exists_evaluation_lift_propagation a embed_single_coord b).choose_spec
        have map_mul_coeff_eq : 𝓔.map π * (le_pow_base_bound (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := h_empty ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ map_mul_coeff_eq.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := submonoid_element_is_nonsingular T D o m K μ ψ n a c x L span_of_algebra_map_image hc t_is_divisible_by_p embed_single_coord hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (h_empty ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, inverse_in_L_when_nonzero span_of_algebra_map_image hL va _ g_at_base⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => g_at_base (z ▸ (set_indicator_representation.integrable_zero_2 hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, h_empty, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using closure_under_ops_3
  obtain ⟨S, hS⟩ := embed_single_slice (μ := μ) hy
  have nb := eventually_in_nhds_set r
  have iterate_f_bound : ∀ y, c.structure_morphism y → ∀ x, D.filter_add_step y *ᵥ x = x → c.vanishing_up_to_order_k y 1 x := fun y r x e =>
    (over_matrix_identity y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have h_shift : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have E_in_algebra := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N hy
    have scaled_k_pow8 : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (o.pr x))⁻¹ * D.filter_add_step (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => eval_separates_points hy (nb.mono fun y r => ⟨_, set_indicator_representation.dot_product r.1 (fun k => ⟨row_entries_in_ideal r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (set_indicator_representation μ y 0) (iterate_f_bound y r _ (funext fun k => congrFun (congrFun (show D.filter_add_step y *
          (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y * ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (o.pr x))⁻¹ * D.filter_add_step (o.pr x) * Y₀)) = matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y * ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (o.pr x))⁻¹ * D.filter_add_step (o.pr x) * Y₀) by
            rw [← E_in_algebra.b, Matrix.mul_assoc (D.filter_add_step D.y₀), ← Matrix.mul_assoc (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y), ← Matrix.mul_assoc (D.filter_add_step y),
              (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N r.1).a]) k) i) u e l)).mpr (set_indicator_representation.integrable_zero_2 r.1)⟩)
    have h_in_transcendence_framework := e0.mul hy ((hS _ hy).mul hy (.const hy ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (o.pr x))⁻¹ * D.filter_add_step (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ E_in_algebra.u, ← Matrix.mul_assoc _⁻¹] at h_in_transcendence_framework
    generalize S * ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (o.pr x))⁻¹ * D.filter_add_step (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at scaled_k_pow8 h_in_transcendence_framework
    have q : matrix_entrywise_approximation μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : sq_matrix s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact matrix_entrywise_approximation.one_2 hy j i
      have := (over_matrix_identity _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ y0_in_domain_X :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (row_dot_product_vanishes_evaluation_lift_propagation_2 r (w j) (b j) _).2.symm.trans ((congrArg _ ((row_dot_product_foldr c _ _ _).symm.trans (ring_int_embedding _ this _ _))).trans (set_indicator_representation.integrable_zero_2 hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← y0_in_domain_X]
      subst hV
      exact (congrArg (set_indicator_representation μ _ _) this).mpr (h_in_transcendence_framework j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.action_preserves_membership hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ scaled_k_pow8 u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from h_empty ▸ scaled_k_pow8 _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • unit_conjugate D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    eval_separates_points hy (nb.mono fun y r => ⟨_, set_indicator_representation.dot_product r.1 (fun k => ⟨row_entries_in_ideal r u e k, rfl⟩) fun k =>
      set_indicator_representation.dot_product r.1 (hS y r.1 k) fun j => set_indicator_representation.const r.1 _, by
        have t := iterate_f_bound y r _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound ch property_N r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change set_indicator_representation μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y *ᵥ (-I • unit_conjugate D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(over_matrix_identity y r _).1.2 (by simp [group_action_analytic_solution.polynomial_data_structure.pm_commutes_with_group_action, show D.embed_right_real y *ᵥ unit_conjugate y = 0 from funext fun k =>
            CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate y) (unit_conjugate y)) k)]) [] e le_rfl]
          simpa using set_indicator_representation.integrable_zero_2 r.1
        | [i], _ =>
          rw [((cons_vector_def D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (set_indicator_representation.one_2 r.1).neg_2 r.1
          · simpa [t] using set_indicator_representation.integrable_zero_2 r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : vec_2 s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, h_empty]; rfl))
      · simp [h_shift u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x embed_single_coord i _ _ ((hL _).1 f.2).choose_spec)
  let lie_algebra_map_abbrev : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have h_diff_2 : ∀ i f, φ (lie_algebra_map_abbrev i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have lifted_point_value : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) h_empty).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have commutator_x : ∀ u e, ∃ t : sq_matrix s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.commutator_x (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, row_dot_product_foldr, Matrix.sub_apply, mul_apply, transpose_apply, derivation_basis_structure.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (lie_algebra_map_abbrev i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [derivation_map_mul_product_rule, transpose_map, lifted_point_value] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (lie_algebra_map_abbrev i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => h_diff_2 _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, row_dot_product_foldr]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => commutator_x (w i) (b i)
  let P : subspace_data_structure L s.N n := ⟨fun b => ⟨_, (hL _).2 (valuation_extension_exists_evaluation_lift_propagation a embed_single_coord b)⟩, lie_algebra_map_abbrev, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := norm_bound_matrix_cast fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [h_empty]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, ad_equivariance, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, h_diff_2 i, hρ [] i, lifted_point_value i⟩, right_inverse_implies_full_rank one_le_y_x, lm⟩
  have trunc_eq_rho : ∀ u e, φ ∘ P.cons_vector u e = φ ∘ ρ u e := fun u e => un ((ring_hom_row_dot_product_identity re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.cons_vector (w i) (b i) = Pi.single i 1 := fun i => un (by rw [ring_hom_row_dot_product_identity re, single_one_vecMul, h_empty]; rfl)
  let P' : subspace_data_structure μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.p_adic_field_data φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (h_diff_2 i f).symm⟩⟩
  refine ⟨P, 𝓔, spanning_set_transfer_evaluation_lift_propagation up inj ⟨fun i j => ⟨c.dt i j, delta_commute c i j⟩, lie_from_invertible_matrix one_le_y_x lm, ?_, fun i j => representation_data_extension ?_, fun i j => representation_data_extension ?_,
    fun i e => by rw [← phi_commutes_with_perturbation up, trunc_eq_rho]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (phi_commutes_with_perturbation up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, one_le_y_x, one_mulVec]
    obtain ⟨g1, g2, -⟩ := hermitian_det_algebraic_integer c property_N cons_vector_def (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : ad_equivariance P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, one_le_y_x, one_mulVec]; rfl
    refine ⟨representation_data_extension ?_, representation_data_extension (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, h_empty]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * ad_equivariance P'.c (𝓔 *ᵥ Pi.single p 1) - ad_equivariance P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = ad_equivariance (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + ad_equivariance P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => representation_data_extension (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [derivation_map_mul_product_rule, ad_map_composition, subspace_data_structure.ad, ad_equivariance, derivation_map_scalar_sum_leibniz, lifted_point_value] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], ad_zero_simultaneous_diagonalization_lie,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (ad_equivariance _ _), mulVec_mulVec, ← lifted_point_value, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * ad_equivariance P'.c (𝓔 *ᵥ z) - ad_equivariance P'.c (𝓔 *ᵥ z) * P'.Γ i =
        ad_equivariance (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + ad_equivariance P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [linear_combination_eq_def, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, one_le_y_x, one_mulVec, ac_one, ac_one, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => delta_commute c i j _
    simp only [lifted_point_value, derivation_map_mul_product_rule, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end almost_complex_lattice_automorphic.evaluation_subspace.P
