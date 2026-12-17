import Proofs.computable_function_closure
import Proofs.contour_integral_moment
import Proofs.additive_spec_hom

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X} {σ : RingAut ℂ}

open Metric Polynomial in
theorem local_division_factorization_theta_function_analytic_lattice {W : Set (Fin g → ℂ)} (hW : IsOpen W) {x} (hx : x ∈ W) {p b : (Fin g → ℂ) → ℂ}
    (hp : DifferentiableOn ℂ p W) (hb : DifferentiableOn ℂ b W) (h₀ : ∃ᶠ z in 𝓝 x, b z ≠ 0) :
    ∃ (W₁ : Set _) (q p' : (Fin g → ℂ) → ℂ), IsOpen W₁ ∧ x ∈ W₁ ∧ W₁ ⊆ W ∧ DifferentiableOn ℂ q W₁ ∧
      DifferentiableOn ℂ p' W₁ ∧ (∀ z ∈ W₁, p z * q z = p' z * b z) ∧ ∀ W₂ ⊆ W₁, IsOpen W₂ →
        ∀ a a' : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ a W₂ → DifferentiableOn ℂ a' W₂ →
          (∀ z ∈ W₂, p z * a z = a' z * b z) →
            ∃ c, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z * q z := by
  obtain ⟨v, boolean_component_weight⟩ := nonvanishing_implies_directional_nonvanishing hW hx hb h₀
  have supported_by_K_only : Continuous fun q : (Fin g → ℂ) × ℂ => q.1 + q.2 • v := by fun_prop
  have C_r2_times_combined_plus_T_pow := hW.preimage supported_by_K_only
  have dp : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => p (q.1 + q.2 • v)) _ :=
    hp.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  have fourier_transform_sum_b_identity : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => b (q.1 + q.2 • v)) _ :=
    hb.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  obtain ⟨r, η, poly_f, -, eta_pos, hη⟩ := nonvanishing_on_sphere_near_point C_r2_times_combined_plus_T_pow fourier_transform_sum_b_identity (w := x) (by simpa) boolean_component_weight one_pos
  have sigma_mem_W_iff : ball x η ⊆ W := fun z hz => by simpa using (hη z hz).1 0 (mem_closedBall_self poly_f.le)
  have cone_eval_polynomial_analytic : ∀ {f : (Fin g → ℂ) → ℂ}, DifferentiableOn ℂ f W → ∀ z ∈ ball x η,
      AnalyticOnNhd ℂ (fun ζ : ℂ => f (z + ζ • v)) (closedBall 0 r) := fun hf z hz ζ k =>
    (analytic_continuation_bounds.differentiable_implies_analytic_analytic_continuation_bounds hW hf _ ((hη z hz).1 ζ k)).fun_comp_of_eq (by fun_prop) rfl
  let φ := fun z => (fun ζ : ℂ => p (z + ζ • v)) / fun ζ : ℂ => b (z + ζ • v)
  have core := fun z hz => rational_function_contour_integral_main poly_f (cone_eval_polynomial_analytic hp z hz) (cone_eval_polynomial_analytic hb z hz) (hη z hz).2
  have lie_algebra_map_abbrev : ∀ S, DifferentiableOn ℂ (fun z => contour_integral_moment_map (φ z) r S) (ball x η) := fun S z hz => by
    simp only [contour_integral_moment_map, lsum_apply, Polynomial.sum, LinearMap.smulRight_apply]
    refine (DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_const_smul (contour_integral_differentiable_theta_function_analytic_lattice
      (fourier_transform_sum_b_identity.continuousOn.isOpen_inter_preimage C_r2_times_combined_plus_T_pow isOpen_compl_singleton)
      (F := fun q => q.2 ^ k * (p (q.1 + q.2 • v) * (b (q.1 + q.2 • v))⁻¹))
      (DifferentiableOn.mul (by fun_prop) ((dp.mono fun _ k => k.1).mul
        ((fourier_transform_sum_b_identity.mono fun _ k => k.1).inv fun _ k => k.2))) poly_f.le fun ζ k =>
      ⟨(hη z hz).1 ζ (sphere_subset_closedBall k), (hη z hz).2 ζ k⟩) _).differentiableWithinAt
  have generator_difference : ∀ {d : ℕ} (A : (Fin g → ℂ) → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j, DifferentiableOn ℂ (A · i j) (ball x η)) →
        DifferentiableOn ℂ (fun z => (A z).det) (ball x η) := fun A hA => by
    simp only [det_apply']
    refine .fun_sum fun σ _ => .const_mul ?_ _
    induction (Finset.univ : Finset (Fin _)) using Finset.induction_on with
    | empty => simp
    | insert i s k ih => simpa only [Finset.prod_insert k] using (hA _ _).fun_mul ih
  have ex : ∃ d : ℕ, ∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < d ∧ annihilated_by_all_contour_integrals (φ z) r S := by
    by_contra! k
    choose y parameter_y_at_least_one y2 using k
    choose T hT using fun d => nonvanishing_determinant_from_trivial_annihilator fun S a b => by_contra fun c => y2 d S c a b
    have := (isOpen_ball (x := x) (ε := η)).baireSpace
    obtain ⟨z, hz⟩ := @Dense.nonempty _ _ _ ⟨⟨x, mem_ball_self eta_pos⟩⟩ (dense_iInter_of_isOpen_nat
      (f := fun d => {z : ball x η | (of fun a (i : Fin d) => contour_integral_moment_map (φ z) r (X ^ i.1 * T d a)).det ≠ 0})
      (fun d => isOpen_ne_fun (generator_difference _ fun _ _ => lie_algebra_map_abbrev _).continuousOn.domRestrict continuous_const)
      fun d z => mem_closure_iff_frequently.2 (by
        have := nonvanishing_on_ball_persists (generator_difference _ fun _ _ => lie_algebra_map_abbrev _) (parameter_y_at_least_one d) (hT d) z z.2
        rwa [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq, frequently_map] at this))
    obtain ⟨Q, q0, q_bracket_bound⟩ := (core z z.2).1
    exact q0 (annihilated_polynomial_zero_via_nondegenerate_matrix (Set.mem_iInter.1 hz (Q.natDegree + 1)) Q (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)) q_bracket_bound)
  obtain ⟨d, hd, y, parameter_y_at_least_one, y2⟩ : ∃ d : ℕ,
      (∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < (d + 1 : ℕ) ∧ annihilated_by_all_contour_integrals (φ z) r S) ∧
      ∃ z ∈ ball x η, ∀ S : ℂ[X], S ≠ 0 → S.degree < d → ¬ annihilated_by_all_contour_integrals (φ z) r S := by
    classical
    obtain ⟨d, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun e => by
      obtain ⟨S, a, b, -⟩ := Nat.find_spec ex x (mem_ball_self eta_pos)
      exact a (polynomial_degree_bound_expansion (e ▸ b))
    exact ⟨d, (show Nat.find ex = d + 1 from e) ▸ Nat.find_spec ex, by simpa using Nat.find_min ex (e ▸ d.lt_succ_self)⟩
  obtain ⟨T, hT⟩ := nonvanishing_determinant_from_trivial_annihilator fun S a b => by_contra fun c => y2 S c a b
  let A := fun z => of fun a (i : Fin d) => contour_integral_moment_map (φ z) r (X ^ i.1 * T a)
  have to_matrix_map := generator_difference A fun _ _ => lie_algebra_map_abbrev _
  have h_lift_growth_bound := nonvanishing_on_ball_persists to_matrix_map parameter_y_at_least_one hT
  have monomial_product_def_monomial_vanishing : ∀ c : Fin d → ℂ, (X ^ d + ∑ i, C (c i) * X ^ i.1).Monic ∧
      (X ^ d + ∑ i, C (c i) * X ^ i.1).degree = d := fun c => ⟨monic_X_pow_add (degree_sum_fin_lt c),
    by rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      degree_X_pow]⟩
  have key := fun z hz (h : (A z).det ≠ 0) c hc => ((core z hz).2 _ (by
    obtain ⟨S, a, b, e⟩ := hd z hz
    exact existence_of_annihilated_polynomial_via_cramer h a b e (c := c) hc)).imp_right fun k => k (monomial_product_def_monomial_vanishing c).1 fun S a =>
      annihilated_polynomial_zero_via_nondegenerate_matrix h S ((monomial_product_def_monomial_vanishing c).2 ▸ a)
  choose c c1 c2 using fun i => rado_kugelschmidt_multidim isOpen_ball (C := max r 1 ^ d * d.choose (d / 2))
    (f := fun z => (A z).cramer (fun a => -contour_integral_moment_map (φ z) r (X ^ d * T a)) i)
    (generator_difference _ fun a j => by
      simp only [updateCol_apply]
      split_ifs
      exacts [(lie_algebra_map_abbrev _).neg, lie_algebra_map_abbrev _]) to_matrix_map h_lift_growth_bound fun z hz h => by
      have e := fun i => (div_mul_cancel₀ ((A z).cramer (fun a => -contour_integral_moment_map (φ z) r (X ^ d * T a)) i) h).symm
      have := coeff_bdd_of_roots_le (RingHom.id ℂ) (monomial_product_def_monomial_vanishing _).1 (IsAlgClosed.splits _)
        (natDegree_eq_of_degree_eq_some (monomial_product_def_monomial_vanishing _).2).le
        (fun ζ k => ((key z hz h _ e).2.1 ζ (by simpa using (mem_roots'.1 k).2)).1) i
      rw [e i, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [coeff_X_pow, Fin.val_inj, i.2.ne] using this
  replace key := fun z hz h => key z hz h (c · z) fun i => c2 i z hz
  let G := fun q : (Fin g → ℂ) × ℂ => (X ^ d + ∑ i, C (c i q.1) * X ^ i.1).eval q.2
  have cone_membership_divisibility : DifferentiableOn ℂ G (Prod.fst ⁻¹' ball x η) := by
    simp only [G, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    exact .add (by fun_prop) (.fun_sum fun i _ =>
      ((c1 i).comp (f := Prod.fst) differentiableOn_fst fun _ k => k).mul (by fun_prop))
  have h_coeff_bound_6 := (isOpen_ball (x := x) (ε := η)).preimage (continuous_fst (Y := ℂ))
  have dq : DifferentiableOn ℂ (fun z => G (z, 0)) (ball x η) := cone_membership_divisibility.comp (by fun_prop) fun _ k => k
  have h_splitting_succ : DifferentiableOn ℂ (fun z => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r),
      (ζ - 0)⁻¹ * (G (z, ζ) * p (z + ζ • v) / b (z + ζ • v))) (ball x η) := fun z hz =>
    ((contour_integral_quotient_differentiable (h_coeff_bound_6.inter C_r2_times_combined_plus_T_pow) ((cone_membership_divisibility.mono Set.inter_subset_left).mul (dp.mono Set.inter_subset_right))
      (fourier_transform_sum_b_identity.mono Set.inter_subset_right) poly_f fun ζ k => ⟨⟨hz, (hη z hz).1 ζ
        (sphere_subset_closedBall k)⟩, (hη z hz).2 ζ k⟩).const_mul _).differentiableWithinAt
  refine ⟨_, _, _, isOpen_ball, mem_ball_self eta_pos, sigma_mem_W_iff, dq, h_splitting_succ, fun z hz => ?_,
    fun V sV O_leq_V_subring a a' ha ha' e => global_divisibility_from_local_theta_function_analytic_lattice O_leq_V_subring (fun w hw => ?_) fun w hw => ?_⟩
  · have o := isOpen_ball.mem_nhds hz
    exact continuous_at_agree_on_frequent_set (((hp.mono sigma_mem_W_iff).mul dq).continuousOn.continuousAt o)
      ((h_splitting_succ.mul (hb.mono sigma_mem_W_iff)).continuousOn.continuousAt o)
      (((h_lift_growth_bound z hz).and_eventually o).mono fun y k => by
        simpa only [zero_smul, add_zero, Pi.mul_apply, G] using (key y k.2 k.1).1)
  · obtain ⟨y, parameter_y_at_least_one, y2⟩ := (h₀.and_eventually (ball_mem_nhds x eta_pos)).exists
    refine frequently_frequently_nhds.1 (((h_lift_growth_bound w (sV hw)).and_eventually
      (isOpen_ball.mem_nhds (sV hw))).mono fun z k => ?_)
    have o := isOpen_ball.mem_nhds k.2
    exact ((nonvanishing_on_ball_persists (hb.mono sigma_mem_W_iff) y2 parameter_y_at_least_one z k.2).and_eventually
      (((to_matrix_map.continuousOn.continuousAt o).eventually_ne k.1).and o)).mono fun u t t' =>
        t.1 (by simpa using ((key u t.2.2 t.2.1).2.1 0 t').2)
  · simpa using local_divisibility_via_contour_integral ((h_coeff_bound_6.inter (O_leq_V_subring.preimage supported_by_K_only)).inter (isOpen_lt continuous_snd.norm
        (continuous_const (y := r)))) (F := fun q => a (q.1 + q.2 • v))
      (ha.comp (by fun_prop) fun _ k => k.1.2) (cone_membership_divisibility.mono fun _ k => k.1.1) (w := w)
      ⟨⟨sV hw, by simpa⟩, by simpa⟩
      ((Filter.Eventually.frequently (mem_of_superset (nhdsNE_le_cofinite 0
        (finite_setOfPred_isRoot (monomial_product_def_monomial_vanishing (c · w)).1.ne_zero).compl_mem_cofinite) fun _ k => k)).filter_mono
          nhdsWithin_le_nhds)
      fun s s0 => mem_of_superset (O_leq_V_subring.mem_nhds hw) fun y hy => (h_lift_growth_bound y (sV hy)).mono fun z hz k =>
        (key z (k 0 (mem_ball_self s0)).1.1 hz).2.2 s (le_of_forall_lt_imp_le_of_dense fun t s_component => by
          rcases le_total t 0 with c | c
          · exact c.trans poly_f.le
          · simpa [abs_of_nonneg c] using
              le_of_lt (show ‖(t : ℂ)‖ < r from (k t (by simpa [abs_of_nonneg c])).2))
          _ (fun ζ => a' (z + ζ • v)) (ha.comp (by fun_prop) fun ζ m => (k ζ m).1.2)
          (ha'.comp (by fun_prop) fun ζ m => (k ζ m).1.2) fun ζ m => e _ (k ζ m).1.2

end group_action_lifting.T
