import Proofs.analytic_homomorphism_locus
import Proofs.analytic_subring_integrality

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.polynomially_bounded_transcendence_valuation_bounds
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action)

theorem action_mul (hL : inductive_hypothesis) {g : ℕ} (γ δ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (γ * δ).1 τ = H_det_one γ.1 (H_det_one δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : int_to_rat_matrix (γ * δ).1 = int_to_rat_matrix γ.1 * int_to_rat_matrix δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem mod_congruence_implies_trivial_action {g N : ℕ} {γ δ : multiplicative_submultiplicative g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : approx_mod_integer N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem morphism_preserves_ball {n : ℕ} {w kronecker_delta_index : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball kronecker_delta_index r) :
    card_fin_func_bound w ∈ ball (card_fin_func_bound kronecker_delta_index) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem opaque_combinatorial_reduction (zariski_dense_ext : analytic_zariski_dense_extension) (hP1 : F.poly_q) (left_kernel_of_one_minus_eps : good_uniformization_hypotheses.strip_domain_existence) (hA : analytic_on_symmetric_domain_number_theoretic_transfer) (h_intro_var_32 : galois_height_theory) (hL : inductive_hypothesis) : reduction_condition_transcendence_bounded_freeness := by
  intro g M m n h_fderiv_dot L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU val_compatibility hl ok homogeneous_submodule_as_span s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := h_fderiv_dot; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × finite_index_full_lattice g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m) → Fin m ⊕ Bool × finite_index_full_lattice g → ℂ := fun q =>
    Sum.elim q.2 fun k => unit_is_type_fn l c₀ (sym (extract_bool_block k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ integral_closure_with_rationals T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (extract_bool_block b p.2.1) ∈ symm_implies g ∧ rational_theta_series M (sym (extract_bool_block b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := (val_compatibility.matrix_factorization_consequence p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, a_le_t_minus_invR_times_J_with_Q⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (extract_bool_block b (fiber_action_on_point γ.1 p.2).1) = H_det_one (ρ b γ).1 (sym (extract_bool_block b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(val_compatibility.r_equivariance_under_sl2z γ p hp).1, (val_compatibility.r_equivariance_under_sl2z γ p hp).2]
  let cls : Γ → Bool → real_matrix g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have aeval_gen_zero : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (fiber_action_on_point γ.1 p.2) = f (fiber_action_on_point δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, fiber_action_on_point]
    · have hp' := hτ b _ (val_compatibility.val_compatibility.E_element_sum_zero δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := h_intro_var_32 g M h_fderiv_dot c₀ (ρ b (γ * δ⁻¹)) (val_compatibility.st b _).1 (val_compatibility.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact mod_congruence_implies_trivial_action (congrFun e b))
      have h3 : sym (extract_bool_block b (fiber_action_on_point γ.1 p.2).1) = H_det_one (ρ b (γ * δ⁻¹)).1 (sym (extract_bool_block b (fiber_action_on_point δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← action_mul hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show unit_is_type_fn l c₀ (sym (extract_bool_block b (fiber_action_on_point γ.1 p.2).1)) a = unit_is_type_fn l c₀ (sym (extract_bool_block b (fiber_action_on_point δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have aeval_homogeneous_scaling_independence_valuation : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (int_to_complex_polynomial (rename_polynomial_with_factor J))) =
      eval (card_fin_func_bound w) (int_to_complex_polynomial (rename_polynomial_with_factor J)) := fun w => eval_rename _ _ _
  have h_aeval_eq_submodule : ∀ w : Option (Fin n) → ℂ, card_fin_func_bound (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (option_fin_extension_iff.2 fun _ => rfl).symm
  let φ' : integral_closure_with_rationals T →+* ℂ := (G.j.comp (s : L →+* L)).comp (integral_closure_with_rationals T).subtype
  have ratio_le_sum_cross : ∀ a ∈ integral_closure_with_rationals T, val φ' a = G.j (s a) := fun a ha => val_apply_coe φ' ha
  obtain ⟨q, hq, e⟩ := analytic_continuation_membership zariski_dense_ext hP1 x hx G.j (rename (finSuccEquiv n).symm (int_to_complex_polynomial (rename_polynomial_with_factor J)))
    {a | ∃ q, (card_fin_func_bound a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := val_compatibility.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_aeval_eq_submodule], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [aeval_homogeneous_scaling_independence_valuation]; exact (val_compatibility.val_compatibility.mem _ hq).1)
    (fun kronecker_delta_index h0 => by
      rw [aeval_homogeneous_scaling_independence_valuation] at h0
      obtain ⟨r, hr, 𝓑, index_three, box_power, box_scalar_multiple⟩ := val_compatibility.val_compatibility.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (fiber_action_on_point (Function.invFun cls c).1 (t (card_fin_func_bound w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ index_three, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (box_power t ht).2 (card_fin_func_bound w) (morphism_preserves_ball hr hw)
        have hm' := fun w hw => val_compatibility.val_compatibility.E_element_sum_zero _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (card_fin_func_bound (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (card_fin_func_bound w)) w :=
          ((box_power t ht).1 _ (morphism_preserves_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => fiber_action_on_point (Function.invFun cls c).1 (t (card_fin_func_bound w))) w :=
          (DifferentiableAt.comp (g := extend_action (Function.invFun cls c).1) (f := fun w => (t (card_fin_func_bound w)).1) w
            (((left_kernel_of_one_minus_eps _).2.2 _).1 _ (val_compatibility.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m) => unit_is_type_fn l c₀ (sym (extract_bool_block b q.1)) a) w
            (analytic_at_composed_function hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := box_scalar_multiple _ hq (morphism_preserves_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = fiber_action_on_point γ (t (card_fin_func_bound a.1)) from e']
        exact aeval_gen_zero ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (card_fin_func_bound a.1, t (card_fin_func_bound a.1)) ((box_power t ht).2 _ (morphism_preserves_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, primrec_snd_unpair, -, u4⟩, hφ⟩ := homogeneous_submodule_as_span _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (option_fin_extension_iff.1 (rfl : card_fin_func_bound a.1 = card_fin_func_bound a.1) i).trans (option_fin_extension_iff.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [primrec_snd_unpair i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [ratio_le_sum_cross b (algebraic_element_in_integral_closure_analytic_subring_integrality hb), hs b hb])
    (by
      have e1 : (eval (card_fin_func_bound fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [card_fin_func_bound, eval_ring_hom_transcendence_valuation_bounds_3, ratio_le_sum_cross _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i), alg_equiv_fixes_T]
      rw [aeval_homogeneous_scaling_independence_valuation]
      have j_squared_eq_neg_one : J ≠ 0 := fun j_squared_eq_neg_one => val_compatibility.nd (by rw [j_squared_eq_neg_one]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) j_squared_eq_neg_one ?_
      refine alg_indep_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact complex_exponential_at_rational_is_algebraic (by omega) k)
  refine ⟨_, hq, congrArg card_fin_func_bound (funext fun i => ratio_le_sum_cross _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (ratio_le_sum_cross _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (ratio_le_sum_cross _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (ratio_le_sum_cross _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end matrix_quadratic_form_bounds.number_theoretic_transfer.polynomially_bounded_transcendence_valuation_bounds
