import Proofs.fisher_metric_correction
import Proofs.augmented_jacobian_determinant
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open MvPolynomial Filter Topology derivation_frame_existence
namespace valuation_jacobian_determinant
variable {n N e : ℕ} {J : Type} {G : J → hermitian_complex_structure N} {γ : Fin N → (Fin 1 → Fin (n + 1) → Fin N) → hermitian_complex_structure N} {p : E n → E N} {y : E n}
def Val (e : ℕ) (γ : Fin N → (Fin 1 → Fin (n + 1) → Fin N) → hermitian_complex_structure N) (p : E n → E N) (y : E n) (ω : ℂ) : Prop := ∀ l S, ω * eval (p y) (γ l fun _ => S) = p y l ^ e * extended_model p S y
theorem ex (h : exists_good_kahler_form n 1 0 e (Ideal.span (Set.range G)) γ) (m : p y ∈ span_set G) (t : ∀ w, polynomial_evaluation_pairing G (p y) w = 0 → ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u) :
    (∃ ω ≠ 0, Val e γ p y ω) ∧ ∃ l S, eval (p y) (γ l fun _ => S) ≠ 0 := by
  have z : Ideal.span (Set.range G) ≤ RingHom.ker (eval (p y)) := Ideal.span_le.2 (Set.range_subset_iff.2 m.2)
  obtain ⟨w, c, li, sp, c0, v⟩ := h.2 ℂ (RingHom.id ℂ) (p y) m.1 fun f q => z q
  choose a u hw using fun i => t (w i) (_root_.funext fun j => sp.le (Submodule.subset_span ⟨i, rfl⟩) (G j) (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨b, hb⟩ : ∃ b, ∀ S : Fin (n + 1) → Fin N, (Matrix.of fun i j => w i (S j)).det = b * extended_model p S y :=
    ⟨_, fun S => (congrArg Matrix.det (Matrix.ext fun i j => congrFun ((hw i).trans (row (a i) (u i)).symm) (S j))).trans (mul (Matrix.of fun i => Fin.cons (a i) (u i)) S)⟩
  have v' : ∀ l S, eval (p y) (γ l fun _ => S) = c * p y l ^ e * (b * extended_model p S y) := fun l S => (v l fun _ => S).trans (by rw [Fin.prod_univ_one, hb])
  obtain ⟨S, s0⟩ := det_update_col_def li
  obtain ⟨l, integral_operator_analytic⟩ := Function.ne_iff.1 m.1
  rw [hb] at s0
  have index_three := mul_ne_zero c0 (left_ne_zero_of_mul s0)
  refine ⟨⟨_, inv_ne_zero index_three, fun l S => ?_⟩, l, S, (v' l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ integral_operator_analytic)) s0)⟩
  rw [v', inv_mul_eq_iff_eq_mul₀ index_three]
  ring
theorem property_holds (h : exists_good_kahler_form n 1 0 e (Ideal.span (Set.range G)) γ) {p' : E n → E N} {τ : E n → E n} {s : E n → ℂ} {ω : ℂ} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y))
    (t : AnalyticAt ℂ τ y) (d : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : Val e γ p' (τ y) ω) : Val e γ p y (ω * (to_matrix (fderiv ℝ τ y)).det) := fun l S => by
  have k : (to_matrix (fderiv ℝ τ y)).det * _ = _ := non_degeneracy_transfer_matrix_transcendence a.differentiableAt a'.differentiableAt t.differentiableAt d.differentiableAt (q.mono fun _ => And.right) S
  have u := v l S
  rw [q.self_of_nhds.2, loc_scale (h.1 _ _), Pi.smul_apply, smul_eq_mul, add_zero, one_mul] at u
  refine mul_left_cancel₀ (pow_ne_zero (e + (n + 1)) q.self_of_nhds.1) ?_
  linear_combination (to_matrix (fderiv ℝ τ y)).det * u + (s y * p y l) ^ e * k
end valuation_jacobian_determinant
open valuation_jacobian_determinant

theorem implication_between_opaque_props : chart_transition_homogeneous → nonvanishing_function_existence_spectral_sl2_analytic := by
  intro pt n N d e J G Z ε γ pj h
  choose P hP using fun x : Z.M => (pj.c_prime_is_valid _).1 (Z.c_prime_is_valid x) x (mem_chart_source _ x)
  have k := fun x => ex h (hP x).2.self_of_nhds.2.1 fun w => ((hP x).2.self_of_nhds.2.2.2 w).1
  choose Ω h_omega_nonneg sym_implies using fun x => (k x).1
  refine ⟨Ω, fun x => ⟨_, Z.c_prime_is_valid x, mem_chart_source _ x, ?_⟩, h_omega_nonneg⟩
  obtain ⟨l, S, n0⟩ := (k x).2
  have q := hP x
  generalize chartAt (E n) x = c at q n0 ⊢
  generalize P x = p at q n0
  have a := q.2.self_of_nhds.1.1
  have g : AnalyticAt ℂ (fun y => eval (p y) (γ l fun _ => S)) (c x) := (AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp_of_eq' a rfl
  have f : AnalyticAt ℂ (fun y => p y l ^ e * extended_model p S y / eval (p y) (γ l fun _ => S)) (c x) := (((analyticAt_pi_iff.1 a l).fun_pow e).fun_mul (and_of_pred a S)).fun_div g n0
  refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
  filter_upwards [((pt n N d J Z.M G ε c c p p x).1 q).2, g.continuousAt.eventually_ne n0, c.open_target.mem_nhds (c.map_source q.1)] with y r n1 m
  obtain ⟨-, t, s, snd_equivariant_maps_and_constructible_functions_2, w⟩ := (pt n N d J Z.M G ε c _ p (P (c.symm y)) _).2 ((pt n N d J Z.M G ε c c p p _).1 r).1 ((pt n N d J Z.M G ε _ c _ p _).1 (hP (c.symm y))).1
  have b := r.2.self_of_nhds.1.1
  rw [c.right_inv m] at t snd_equivariant_maps_and_constructible_functions_2 w b
  have rk : pullback_scalar_scaled Ω c y = Ω (c.symm y) * (to_matrix (toP c y)).det := by first | rfl | exact mul_comm _ _
  rw [rk, div_eq_iff n1]
  exact (valuation_jacobian_determinant.property_holds h (τ := chartAt (E n) (c.symm y) ∘ c.symm) b (hP (c.symm y)).2.self_of_nhds.1.1 t snd_equivariant_maps_and_constructible_functions_2 w (sym_implies (c.symm y)) l S).symm
end ideal_saturation_main_theorems.spectral_sl2_analytic
