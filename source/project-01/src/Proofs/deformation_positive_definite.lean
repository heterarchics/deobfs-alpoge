import Proofs.quasi_periodicity_bracket

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis
open Matrix Filter Topology vanishing_ideal_cone_geometry

variable {g : ℕ}

def main_arithmetic_geometry_results (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m

def good_basis_data (c C c' : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  τ.IsSymm ∧ (∀ a b, |(τ a b).re| ≤ 1) ∧ main_arithmetic_geometry_results c' τ ∧ ∃ y : Fin g → ℝ, (∀ a, 0 < y a) ∧
    (∀ a b, |(τ a b).im| ≤ C * y a) ∧
    ∀ m : Fin g → ℝ, c * ∑ a, y a * m a ^ 2 ≤ ∑ a, ∑ b, m a * (τ a b).im * m b

def uniformizer_structure (Q : (doubled_fin_pair g → ℂ) → Matrix (Fin g) (Fin g) ℂ → Prop) (d₀ : doubled_fin_pair g → ℤ)
    (p : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (τ : ℂ → Matrix (Fin g) (Fin g) ℂ) (d : ℂ → doubled_fin_pair g → ℂ),
    (∀ a b, DifferentiableOn ℂ (fun t => τ t a b) (Metric.ball 0 1)) ∧
    (∀ e, DifferentiableOn ℂ (fun t => d t e) (Metric.ball 0 1)) ∧ τ 0 = p ∧
    d 0 = (fun e => (d₀ e : ℂ)) ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0) ∧
    (∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval ![d t e, d t e'] H = 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t).IsSymm ∧ ((τ t).map Complex.im).PosDef ∧ Q (d t) (τ t)

theorem perturbation_preserves_positive_definiteness {c : ℝ} (hc : 0 < c) {τ σ : Matrix (Fin g) (Fin g) ℂ} (h : main_arithmetic_geometry_results c τ)
    (hσ : σ.IsSymm) (hd : ∀ a b, ‖σ a b - τ a b‖ < c / (g + 1)) : (σ.map Complex.im).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_
  · ext a b
    simp [hσ.apply a b]
  have hpos : 0 < ∑ a, m a ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hm
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
  set δ : ℝ := c / (g + 1) with hδ
  have h_delta_nonneg_2 : 0 < δ := by positivity
  have hδ1 : δ * g + δ = c := by rw [hδ]; field_simp
  have h1 : m ⬝ᵥ τ.map Complex.im *ᵥ m - ∑ a, ∑ b, δ / 2 * (m a ^ 2 + m b ^ 2) ≤
      m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have := abs_le.1 ((Complex.abs_im_le_norm _).trans (hd a b).le)
    rw [Complex.sub_im] at this
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sq_nonneg (m a + m b)),
      mul_nonneg (sub_nonneg.2 this.2) (sq_nonneg (m a - m b))]
  have h2 : ∑ a, ∑ b, δ / 2 * (m a ^ 2 + m b ^ 2) = δ * g * ∑ a, m a ^ 2 := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := h m
  rw [star_trivial]
  nlinarith [mul_pos h_delta_nonneg_2 hpos]

theorem weighted_sum_matrix_is_symmetric {K : ℕ} (w : Fin K → Fin g → ℤ) (ζ : Fin K → ℂ) : (moment_matrix w ζ).IsSymm := by
  ext a b
  simp [moment_matrix, mul_comm]

theorem germ_implies_deformation_property {K : ℕ} (w : Fin K → Fin g → ℤ) (hw : Function.Injective (moment_matrix w)) {c : ℝ}
    (hc : 0 < c) (Q : (doubled_fin_pair g → ℂ) → Matrix (Fin g) (Fin g) ℂ → Prop) (d₀ : doubled_fin_pair g → ℤ) (p : Fin K → ℂ)
    (hp : main_arithmetic_geometry_results c (moment_matrix w p)) (h : Germ (fun d ζ => Q d (moment_matrix w ζ)) d₀ p) : uniformizer_structure Q d₀ (moment_matrix w p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  choose H h_alg_indep_apply hH using h7
  have ha : ∀ a b, AnalyticAt ℂ (fun s => moment_matrix w (ζ s) a b) 0 := fun a b =>
    Finset.analyticAt_fun_sum (f := fun j s => ζ s j * ((w j a : ℂ) * (w j b : ℂ))) Finset.univ
      fun j _ => (analyticAt_pi_iff.1 h2 j).fun_mul analyticAt_const
  have hn : ∀ a b, ∀ᶠ s in 𝓝 (0 : ℂ), ‖moment_matrix w (ζ s) a b - moment_matrix w p a b‖ < c / (g + 1) := by
    intro a b
    have := Metric.tendsto_nhds.1 (ha a b).continuousAt.tendsto (c / (g + 1)) (by positivity)
    simpa only [dist_eq_norm, h3] using this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all.2 fun a => eventually_all.2 fun b => (ha a b).eventually_analyticAt).and
      (h1.eventually_analyticAt.and (reduction_coordinate_height_dichotomy.and
        ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
          (eventually_all.2 fun a => eventually_all.2 fun b => hn a b)))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => moment_matrix w (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', h_alg_indep_apply e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨weighted_sum_matrix_is_symmetric _ _,
      perturbation_preserves_positive_definiteness hc hp (weighted_sum_matrix_is_symmetric _ _) (hb _ (hm t ht)).2.2.2.2, (hb _ (hm t ht)).2.2.1⟩⟩
  · exact (((hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t
      (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra kernel_nonzero
    refine hcon ⟨s / r, ?_, fun e => kernel_nonzero ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := hw e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

def counting_deformation_existence {α : Type} [Fintype α] (β : Type) (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) (ε : ℝ)
    (𝔊 : Set (Matrix (Fin g) (Fin g) ℂ)) : Prop :=
  ∃ C : ℝ, ∀ (a : β → α → ℂ) (T : ℝ) (S : Finset (Matrix (Fin g) (Fin g) ℂ))
    (v : Matrix (Fin g) (Fin g) ℂ → doubled_fin_pair g → ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ 𝔊 ∧ (∀ k, ∑ i, a k i * θ i p = 0) ∧ peirce_condition (matrix_linear_map_from_coefficients fun e => (v p e : ℂ)) (lie_ideal_dimension_bounds p) ∧
      ∀ e, |(v p e : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S,
      uniformizer_structure (fun d τ => (∀ k, ∑ i, a k i * θ i τ = 0) ∧ peirce_condition (matrix_linear_map_from_coefficients d) (lie_ideal_dimension_bounds τ)) (v p') p

theorem analytic_functions_yield_counting_bound (h0 : main_subspace_theorem_statement) {α : Type} [Fintype α] (β : Type) [Fintype β]
    (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : Function.Injective (moment_matrix w)) {c : ℝ} (hc : 0 < c) (B : ℝ)
    (hθ : ∀ i, ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (root_of_unity_map ζ) = θ i (moment_matrix w ζ)) ∧
      ∀ q ∈ closure (root_of_unity_map '' {ζ | main_arithmetic_geometry_results c (moment_matrix w ζ)}), AnalyticAt ℂ F q) :
    counting_deformation_existence β θ ε (moment_matrix w '' {ζ | main_arithmetic_geometry_results c (moment_matrix w ζ) ∧ (∀ a b, |(moment_matrix w ζ a b).re| ≤ 1) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  classical
  choose F hF hFa using hθ
  obtain ⟨R, hR⟩ := multivariate_polynomial_encoding_commutator_idempotent_and_matrix_bounds w
  obtain ⟨c₁, hc₁, hA⟩ := bounded_integer_decomposition_commutator_idempotent_and_matrix_bounds w c hc
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) (doubled_fin_pair g) (Fin 3 × doubled_fin_pair g) (doubled_fin_pair g) α β F
    {ζ | main_arithmetic_geometry_results c (moment_matrix w ζ) ∧ (∀ a b, |(moment_matrix w ζ a b).re| ≤ 1) ∧ ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B} B
    (fun ζ h => h.2.2) (fun q hq i => hFa i q
      (closure_mono (Set.image_mono fun ζ h => h.1) hq)) ε hε
  refine ⟨C * c₁ ^ ε, fun a T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := Finset.subset_set_image_iff.1 fun p hp => (hS p hp).1
  have hS2 := fun ζ (h : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ h)
  have hE : ∀ ζ, bezout_coprime_data F a ζ ↔ ∀ k, ∑ i, a k i * θ i (moment_matrix w ζ) = 0 := fun ζ => by
    simp only [bezout_coprime_data, hF]
  have hT' : T ≤ c₁ * T := le_mul_of_one_le_left (by linarith) hc₁
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c₁ * T) S' (fun ζ => v (moment_matrix w ζ)) a R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => ⟨hS' hp, (hE p).2 (hS2 p hp).2.1, (hR _ _).2 (hS2 p hp).2.2.1,
      fun e => ((hS2 p hp).2.2.2 e).trans hT'⟩)
    (fun p' hp' => by
      obtain ⟨A, a1, a2, a3⟩ := hA (v (moment_matrix w p')) T hT (hS2 p' hp').2.2.2
      exact ⟨A, a1, fun s ζ hs h => (hR _ _).2 (a2 s ζ hs ((hR _ _).1 h)),
        fun p hp h => a3 p (hS' hp).2.1 (hS' hp).1 ((hR _ _).1 h)⟩)
    (by
      rw [Finset.card_image_of_injective _ hw] at hcard
      rwa [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc])
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp',
    germ_implies_deformation_property w hw hc _ _ p (hS' hp).1 ?_⟩
  simpa only [hE, hR] using hG

theorem union_of_counting_sets_preserves_property {α : Type} [Fintype α] (β : Type) (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) (ε : ℝ)
    {n : ℕ} (𝔊 : Fin n → Set (Matrix (Fin g) (Fin g) ℂ)) (h : ∀ i, counting_deformation_existence β θ ε (𝔊 i))
    (h_matrix_set : Set (Matrix (Fin g) (Fin g) ℂ)) (hc : ∀ p ∈ h_matrix_set, ∃ i, p ∈ 𝔊 i) : counting_deformation_existence β θ ε h_matrix_set := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun a T S v hT hS hcard => ?_⟩
  have h1 : S.card ≤ ∑ i, (S.filter fun p => p ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc p (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have h2 : ∑ i, C i * T ^ ε < ∑ i, ((S.filter fun p => p ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast h1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt h2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i a T _ v hT (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩

theorem analytic_extension_on_divisible_lattice (h0 : main_subspace_theorem_statement) (hch : local_analytic_covering) {α : Type} [Fintype α] (β : Type) [Fintype β]
    (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (hN : 0 < N) {c c' : ℝ} (C : ℝ)
    (hc : 0 < c) (hc' : 0 < c')
    (hθ : ∀ (K : ℕ) (w : Fin K → Fin g → ℤ), (∀ j a, (N : ℤ) ∣ w j a) → ∀ i, ∃ F : (Fin K → ℂ) → ℂ,
      (∀ ζ, F (root_of_unity_map ζ) = θ i (moment_matrix w ζ)) ∧
        ∀ q ∈ closure (root_of_unity_map '' {ζ | main_arithmetic_geometry_results c' (moment_matrix w ζ)}), AnalyticAt ℂ F q) :
    counting_deformation_existence β θ ε {τ | good_basis_data c C c' τ} := by
  obtain ⟨n, K, w, B, h1, h2, h3⟩ := hch g N c C hN hc
  refine union_of_counting_sets_preserves_property β θ ε _ (fun i => analytic_functions_yield_counting_bound h0 β θ hε (w i) (h2 i) hc' B (hθ _ _ (h1 i))) _ ?_
  rintro τ ⟨a1, a2, a3, y, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩
  obtain ⟨i, ζ, rfl, hζ⟩ := h3 τ y a1 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five a2 iterate_ack_four_le_ack_six
  exact ⟨i, ζ, ⟨a3, a2, hζ⟩, rfl⟩

theorem finite_generator_ideal_of_variety {κ : Type} [Finite κ] (s : Set (MvPolynomial κ ℂ)) :
    ∃ (n : ℕ) (P : Fin n → MvPolynomial κ ℂ), ∀ x : κ → ℂ,
      (∀ i, MvPolynomial.eval x (P i) = 0) ↔ ∀ Q ∈ s, MvPolynomial.eval x Q = 0 := by
  obtain ⟨n, P, hP⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (Ideal.span s))
  refine ⟨n, P, fun x => ?_⟩
  have h1 : (∀ Q ∈ s, MvPolynomial.eval x Q = 0) ↔
      Ideal.span s ≤ RingHom.ker (MvPolynomial.eval x) := by
    rw [Ideal.span_le]
    rfl
  rw [h1, ← hP, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem analytic_at_mv_poly_eval {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : κ → E → ℂ) (q : E)
    (h : ∀ i, AnalyticAt ℂ (F i) q) (P : MvPolynomial κ ℂ) :
    AnalyticAt ℂ (fun x => MvPolynomial.eval (fun i => F i x) P) q := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p p' h1 h2 => simpa using h1.fun_add h2
  | mul_X p i h1 => simpa using h1.fun_mul (h i)

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis
