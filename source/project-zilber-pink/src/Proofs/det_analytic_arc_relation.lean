import Proofs.star_matrix_relations

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix Complex Filter Topology MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (E symplectic_family_condition E_relates_diag_y0_diag_y p_adic_lift_bound gamma_decomposition_galois_analytic_approximation group_action_preserves_subset zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) {x y : vec_2 D.n ℝ} {f : function_fin_to_complex D} {k m r : ℕ} {S : Set (vec_2 D.n ℝ)} {s : ℂ}

theorem det_matrix_analytic (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.special_theta_set q).det) q :=
  (det_adjugate_in_subalgebra (𝓡 := analytic_at_subalgebra_analytic_approximation_and_hat_transform q) (F := fun q => M * K.special_theta_set q) fun _ _ => map_finset_sum_matrix (fun _ => analyticAt_const) fun l => map_finset_sum_matrix
    (N.matrix_regularity_and_sqrt.is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => map_finset_sum_matrix (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem exists_tau_matching_JQ (minimal_bound_implies_main : structure_full_axioms) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((minimal_bound_implies_main D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((minimal_bound_implies_main D K).2.1 (s, v)).2]
  simp [matrix_inverse_data.V, L.ad_zero_simultaneous_diagonalization_lie, mul_div_cancel₀ _ s0]

variable {θ θ' : vec_2 D.n ℝ → Fin r → ℂ} {G G' : vec_2 D.n ℝ → sq_matrix D.n ℂ}
theorem lift_to_QD (group_action_cocycle : analytic_continuation_relation) (minimal_bound_implies_main : structure_full_axioms) (delta_eq_difference : jet_bundle_axioms) (h_frobenius_axioms : frobenius_lift_theta_axioms_bundle) (c : compatible_data D) (delta_x_expansion_sum : K.flat_up_to_order c k θ θ')
    (h_main_implication : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : growth_bound_structure D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, analytic_at_point_galois_descent_framework D (θ' · i) x) ∧ ∀ a b, analytic_at_point_galois_descent_framework D (G' · a b) x) : ∀ q ∈ differential_matrix_data K S,
    (∀ P, (∀ q ∈ differential_matrix_data K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ differential_matrix_data K D.X, hat_predicate K Q k m (.id ℂ) 1 θ G (alternating_bilinear_form_siegel_parabolic_covering K · q) q) →
      hat_predicate K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.special_theta_set q).det) q := fun q hq => by
  obtain ⟨⟨minimal_bound_witness, s0⟩, a1, a2, -⟩ := group_action_cocycle _ _ K.V (minimal_bound_implies_main D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (differential_matrix_data K S) := ⟨minimal_bound_witness ⊓ ⨅ q : differential_matrix_data K S, (analytic_at_subalgebra_analytic_approximation_and_hat_transform q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ differential_matrix_data K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.analytic.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((exists_tau_matching_JQ K minimal_bound_implies_main c.ok.2.2.2.1 _).comp (delta_eq_difference D K c).2.1.2)
        (Eventually.mono (nonzero_cd_image_in_nhds K D_DX c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have analytic : ∀ k f, (∀ x ∈ S, analytic_at_point_galois_descent_framework D f x) → AnalyticOnNhd ℂ (K.hat k f) (differential_matrix_data K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact hat_analytic_at_cd K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨delta_x_expansion_sum i, analytic _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨h_main_implication i j, analytic _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (dvd_map K.V (0, 1 *ᵥ Pi.single l 1) F, dvd_map K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => analytic_fderiv_composition_analytic_approximation_and_hat_transform (((hS _ _).1 u).2 q h) ((minimal_bound_implies_main D K).1 _ _)⟩
  refine ⟨fun P => T _ (computable_pred_mem_list (σ := c.σ) cs h1 P), fun Q => transpose_2 (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := alternating_bilinear_form_siegel_parabolic_covering K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.special_theta_set q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (det_matrix_analytic K _ q)⟩⟩
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := h_frobenius_axioms D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ l_fixes_vector_c).2.1 one_ne_zero)) (det_product_in_relation (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((det_matrix_analytic K _ _).continuousAt.eventually_ne f1).mono fun q h => insert_root h _ _ _ _ _)

theorem transfer_prop_b (ch : N.arc_relation_property) (property_N : N.structural_axioms) (group_action_cocycle : analytic_continuation_relation) (minimal_bound_implies_main : structure_full_axioms) (delta_eq_difference : jet_bundle_axioms) (witt_trunc_lift : uniform_growth_bound) (it : analytic_function_axioms) (h_frobenius_axioms : frobenius_lift_theta_axioms_bundle) : universal_equivalence_and_implication_subgroup_valuation_equivalence := by
  intro D K k r θ bs c θ' m G G' S hG delta_x_expansion_sum h_main_implication op pc m0 ho x hx
  have sp := lift_to_QD K group_action_cocycle minimal_bound_implies_main delta_eq_difference h_frobenius_axioms c delta_x_expansion_sum h_main_implication op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [hat_eval_at_cd K hx]
          exact (P_holds_for_algebra_map p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [hat_eval_at_cd K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := unique_solution_bound K ch property_N it minimal_bound_implies_main witt_trunc_lift bs hG
  obtain ⟨R, hR⟩ := zmod_char_group_homomorphism K minimal_bound_implies_main Q k m
  have etale_and_subring : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [hat_eval_at_cd K hX, hat_eval_at_cd K hy, one_pow, one_mul]
    exact e.symm
  have extended_structure_polynomial_ring_hom_triangulation := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [hat_predicate, etale_and_subring] at extended_structure_polynomial_ring_hom_triangulation
  have eg := (hat_matrix_eval_at_cd K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := pointwise_algebraic_independence_and_height_bound c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) extended_structure_polynomial_ring_hom_triangulation
    ((congrArg det (hat_matrix_eval_at_cd K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (delta_eq_difference D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (star_matrix_relations K).2
    (by simp only [alternating_bilinear_form_siegel_parabolic_covering, eval_at_cd K hy, (special_theta_set K hy ch property_N).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (eval_at_cd K hX)).trans (special_theta_set K hX ch property_N).2.2) (eg.symm ▸ lifted_char_poly_eval K hy ch property_N (hG.2 y hy).1) fun _ => rfl
  have extended_weight_root_height_bounds_3 := w_of_WEx_identity
  rw [eg, hat_matrix_eval_at_cd K hX] at extended_weight_root_height_bounds_3
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← extended_weight_root_height_bounds_3, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one D_DX ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w w_of_EE_identity op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [pair_action_identity] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.matrix_regularity_and_sqrt.unit_product c.ok.2.2.1 ⟨w_of_EE_identity ▸ isUnit_one, W_cubed_zero⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (group_action_cocycle _ _ K.V (minimal_bound_implies_main D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (and_for_large_k K k m θ G 1 j, and_for_large_k K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.filter_add_step x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [W_Ex_zero_if_EE_eigen, eval_at_cd K hX, ← Matrix.mul_assoc (D.filter_add_step x), (special_theta_set K hX ch property_N).1]
    rw [← (special_theta_set K hy ch property_N).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.filter_add_step x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.filter_add_step x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val etale_and_subring w_of_EE_identity w_of_WEx_identity j, fun z => ⟨_, computable_pred_mem_list (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [dvd_map],
        .of_forall fun _ => by simp [dvd_map]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, extended_weight_root_height_bounds_3, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) h_val_eq_max).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end almost_complex_lattice_automorphic.galois_descent_framework.S
