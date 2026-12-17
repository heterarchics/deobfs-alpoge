import Proofs.deformation_positive_definite
import Proofs.gaussian_fourier_approx

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.galois_descent_framework
open Matrix Filter Topology matrix_quadratic_form_bounds.noetherian_fiberwise_analysis MvPolynomial

abbrev neighborhood_structure (G : ℕ) := Matrix (Fin G) (Fin G) ℂ
def eval_grid_pair {G : ℕ} (T : neighborhood_structure G) (p : Fin G × Fin G) : ℂ := T p.1 p.2

section
variable {G K : ℕ} {ι α : Type}

def analytic_deformation_condition [Fintype ι] (Q : (ι → ℂ) → neighborhood_structure G → Prop) (d₀ : ι → ℤ) (p : neighborhood_structure G) : Prop :=
  ∃ (d : ℂ → ι → ℂ) (T : ℂ → neighborhood_structure G), AnalyticAt ℂ d 0 ∧ (∀ a b, AnalyticAt ℂ (fun s => T s a b) 0) ∧ T 0 = p ∧
    d 0 = (fun e => (d₀ e : ℂ)) ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), T s = p) ∧
    (∀ᶠ s in 𝓝 (0 : ℂ), (T s).IsSymm ∧ Q (d s) (T s)) ∧
    ∀ e e' : ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), eval ![d s e, d s e'] H = 0

def nat_le_mul_bound (δ : ℕ) (ι L κ β : Type) [Fintype ι] (θ : neighborhood_structure G → α → ℂ) (ε : ℝ) (𝔊 : Set (neighborhood_structure G)) : Prop :=
  ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (neighborhood_structure G)) (v : neighborhood_structure G → ι → ℤ) (f : β → MvPolynomial α ℂ)
    (R : L → MvPolynomial (ι ⊕ Fin G × Fin G) ℂ), 1 ≤ X → (∀ k, (f k).totalDegree ≤ δ) →
    (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, p ∈ 𝔊 ∧ (∀ k, eval (θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (eval_grid_pair p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → Fin G × Fin G → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : neighborhood_structure G, Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * eval_grid_pair Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (eval_grid_pair T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (eval_grid_pair (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (eval_grid_pair p)) (R l) = 0) →
        ∀ k, ‖∑ j, (A k j : ℂ) * eval_grid_pair p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, analytic_deformation_condition (fun d T => (∀ k, eval (θ T) (f k) = 0) ∧
      ∀ l, eval (Sum.elim d (eval_grid_pair T)) (R l) = 0) (v p') p

theorem symmetric_matrix_counting_union {δ : ℕ} {L κ β : Type} [Fintype ι] {θ : neighborhood_structure G → α → ℂ} {ε : ℝ} {n : Type} [Fintype n]
    (𝔊 : n → Set (neighborhood_structure G)) (h : ∀ i, nat_le_mul_bound δ ι L κ β θ ε (𝔊 i)) (h_matrix_set : Set (neighborhood_structure G))
    (hc : ∀ p ∈ h_matrix_set, ∃ i, p ∈ 𝔊 i) : nat_le_mul_bound δ ι L κ β θ ε h_matrix_set := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => p ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc p (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => p ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i X _ v f R hX h1 h2 (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) (fun p' hp' => by
      obtain ⟨A, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hA p' (Finset.mem_filter.1 hp').1
      exact ⟨A, bound_iterated, k_leq_R_bound, fun p hp => card_le_two_pow_T p (Finset.mem_filter.1 hp).1⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩

theorem bind1_degree_bound_theta_function_analytic_deformation {σ τ : Type} (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (φ : MvPolynomial σ ℂ) : (bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))

def one_le_pow_2 (ι : Type) (b : Fin K → ℤ) : MvPolynomial (ι ⊕ Fin K) ℂ := ∑ j, C (b j : ℂ) * X (Sum.inr j)

theorem linear_form_degree_le_one_theta_function_analytic_deformation (b : Fin K → ℤ) : (one_le_pow_2 ι b).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, totalDegree_X]))

theorem linear_form_eval_theta_function_analytic_deformation (b : Fin K → ℤ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    eval (Sum.elim d ζ) (one_le_pow_2 ι b) = ∑ j, (b j : ℂ) * ζ j := by
  simp only [one_le_pow_2, map_sum, map_mul, eval_C, eval_X, Sum.elim_inr]

theorem linear_map_additive {κ : Type} (A : κ → Fin K → ℤ) (s t : Fin K → ℂ) : linear_combination_of_evaluations A (s + t) = linear_combination_of_evaluations A s + linear_combination_of_evaluations A t := by
  funext k
  simp [linear_combination_of_evaluations, mul_add, Finset.sum_add_distrib]

theorem symmetric_matrix_counting_from_injection (h0 : main_subspace_theorem_statement) (δ : ℕ) (L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β]
    [Fintype α] (θ : neighborhood_structure G → α → ℂ) {ε : ℝ} (hε : 0 < ε) {κ' : Type} [Fintype κ'] (Λ : (Fin K → ℂ) → neighborhood_structure G)
    (B : Fin G × Fin G → Fin K → ℤ) (differential_matrix_data : κ' → Fin K → ℤ) (c₀ : κ' → ℂ) (hΛ : ∀ ζ, eval_grid_pair (Λ ζ) = linear_combination_of_evaluations B ζ)
    (hsy : ∀ ζ, (Λ ζ).IsSymm) (hinj : Set.InjOn Λ {ζ | linear_combination_of_evaluations differential_matrix_data ζ = c₀}) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (h_hermite_cond : ∀ ζ ∈ 𝔉, linear_combination_of_evaluations differential_matrix_data ζ = c₀ ∧ ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c) (Q : (Fin K → ℂ) → ℂ)
    (hQ : ∀ q, AnalyticAt ℂ Q q) (h_log_height_nonneg_2 : ∀ ζ, Q (root_of_unity_map ζ) ≠ 0)
    (hθ : ∀ k, ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (root_of_unity_map ζ) = θ (Λ ζ) k * Q (root_of_unity_map ζ)) ∧
      ∀ q ∈ closure (root_of_unity_map '' 𝔉), AnalyticAt ℂ F q) : nat_le_mul_bound δ ι L κ β θ ε (Λ '' 𝔉) := by
  classical
  choose F hF hFa using hθ
  let I : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C₀, hC⟩ := h0 K (max δ 1) ι (L ⊕ κ') (κ ⊕ κ') I β
    (fun b x => ∏ k, F k x ^ b.1 k * Q x ^ (δ - b.1 k)) 𝔉 c (fun ζ h => (h_hermite_cond ζ h).2)
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ =>
      ((hFa k q hq).fun_pow _).fun_mul ((hQ q).fun_pow _)) ε hε
  obtain ⟨c₁, hc₁, le_power_sum_bound, embed_left_real, quarter_min⟩ : ∃ c₁ : ℝ, 1 ≤ c₁ ∧ (∀ j, ∑ p, |(B p j : ℝ)| ≤ c₁) ∧
      (∀ k j, |(differential_matrix_data k j : ℝ)| ≤ c₁) ∧ ∀ k, ‖c₀ k‖ ≤ c₁ := by
    obtain ⟨x, hx⟩ := (Set.finite_range fun j => ∑ p, |(B p j : ℝ)|).bddAbove
    obtain ⟨y, hy⟩ := (Set.finite_range fun p : κ' × Fin K => |(differential_matrix_data p.1 p.2 : ℝ)|).bddAbove
    exact ⟨max (max 1 x) (max y ‖c₀‖), by simp, fun j => (hx ⟨j, rfl⟩).trans (by simp),
      fun k j => (hy ⟨(k, j), rfl⟩).trans (by simp), fun k => (norm_le_pi_norm c₀ k).trans (by simp)⟩
  refine ⟨C₀ * c₁ ^ ε, fun Y S v f R hY hf hR hS hA hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := Finset.subset_set_image_iff.1 fun p hp => (hS p hp).1
  have mem := fun ζ (h : ζ ∈ S') => Finset.mem_image_of_mem Λ h
  have hY' : Y ≤ c₁ * Y := le_mul_of_one_le_left (by linarith) hc₁
  have y_field_eq : c₁ ≤ c₁ * Y := le_mul_of_one_le_right (by linarith) hY
  have hE : ∀ ζ, bezout_coprime_data (fun (b : I) x => ∏ k, F k x ^ b.1 k * Q x ^ (δ - b.1 k)) (fun k b => (f k).coeff b.1) ζ ↔
      ∀ k, eval (θ (Λ ζ)) (f k) = 0 := fun ζ => forall_congr' fun k => by
    have e : ∑ b : I, (f k).coeff b.1 * ∏ k, F k (root_of_unity_map ζ) ^ b.1 k * Q (root_of_unity_map ζ) ^ (δ - b.1 k) =
        eval (θ (Λ ζ)) (f k) * ∏ _k : α, Q (root_of_unity_map ζ) ^ δ := by
      rw [eval_eq', Finset.sum_subset (s₂ := I) (fun b hb => Finset.mem_Iic.2 fun i =>
        ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
        (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), Finset.sum_mul, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have : b.1 i ≤ δ := Finset.mem_Iic.1 b.2 i
      rw [hF, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' this]
    rw [e, mul_eq_zero, or_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (h_log_height_nonneg_2 ζ))]
  let R' : L ⊕ κ' → MvPolynomial (ι ⊕ Fin K) ℂ := Sum.elim
    (fun l => bind₁ (Sum.elim (fun e => X (Sum.inl e)) fun p => one_le_pow_2 ι (B p)) (R l)) fun k => one_le_pow_2 ι (differential_matrix_data k) - C (c₀ k)
  have hR' : ∀ d ζ, projection_pair_data R' d ζ ↔ (∀ l, eval (Sum.elim d (eval_grid_pair (Λ ζ))) (R l) = 0) ∧ linear_combination_of_evaluations differential_matrix_data ζ = c₀ := by
    intro d ζ
    rw [matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.projection_pair_data, Sum.forall, funext_iff]
    refine and_congr (forall_congr' fun l => ?_) (forall_congr' fun k => ?_)
    · have : (fun i => eval (Sum.elim d ζ) (Sum.elim (fun e => X (Sum.inl e)) (fun p => one_le_pow_2 ι (B p)) i)) =
          Sum.elim d (eval_grid_pair (Λ ζ)) := by
        funext i
        rcases i with e | p
        · simp
        · rw [hΛ]
          exact linear_form_eval_theta_function_analytic_deformation _ _ _
      rw [← this]
      exact Eq.congr_left (eval₂Hom_bind₁ _ _ _ _)
    · simp only [R', Sum.elim_inr, map_sub, eval_C, linear_form_eval_theta_function_analytic_deformation, sub_eq_zero, linear_combination_of_evaluations]
  obtain ⟨p, hp, p', hp', d, ζ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds⟩ := hC (c₁ * Y) S' (fun ζ => v (Λ ζ))
    (fun k b => (f k).coeff b.1) R' (hY.trans hY')
    (by
      rintro (l | k)
      · refine ((bind1_degree_bound_theta_function_analytic_deformation _ ?_ _).trans (hR l)).trans (le_max_left _ _)
        rintro (e | p)
        · exact (totalDegree_X _).le
        · exact linear_form_degree_le_one_theta_function_analytic_deformation _
      · exact ((totalDegree_sub_C_le _ _).trans (linear_form_degree_le_one_theta_function_analytic_deformation _)).trans (le_max_right _ _))
    (fun p hp => ⟨hS' hp, (hE p).2 (hS _ (mem p hp)).2.1,
      (hR' _ _).2 ⟨(hS _ (mem p hp)).2.2.1, (h_hermite_cond p (hS' hp)).1⟩, fun e => ((hS _ (mem p hp)).2.2.2 e).trans hY'⟩)
    (fun p' hp' => by
      obtain ⟨A, a1, a2, a3⟩ := hA _ (mem p' hp')
      have hl : ∀ s k, linear_combination_of_evaluations (Sum.elim (fun k j => ∑ p, A k p * B p j) differential_matrix_data) s (.inl k) =
          ∑ p, (A k p : ℂ) * eval_grid_pair (Λ s) p := by
        intro s k
        simp only [hΛ, linear_combination_of_evaluations, Sum.elim_inl, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      refine ⟨Sum.elim (fun k j => ∑ p, A k p * B p j) differential_matrix_data, ?_, fun s ζ hs h => ?_, fun p hp h => ?_⟩
      · rintro (k | k) j
        · simp only [Sum.elim_inl, Int.cast_sum, Int.cast_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
            (mul_le_mul_of_nonneg_right (le_power_sum_bound j) (by linarith)))
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (a1 k p) (abs_nonneg _)
        · exact (embed_left_real k j).trans y_field_eq
      · rw [hR'] at h ⊢
        have e1 : eval_grid_pair (Λ (ζ + s)) = eval_grid_pair (Λ ζ + Λ s) := by
          rw [hΛ, linear_map_additive, ← hΛ, ← hΛ]
          rfl
        have e2 : linear_combination_of_evaluations differential_matrix_data s = 0 := funext fun k => congrFun hs (.inr k)
        rw [e1, linear_map_additive, e2, add_zero]
        exact ⟨a2 _ _ (hsy s) (hsy ζ) (fun k => (hl s k).symm.trans (congrFun hs _)) h.1, h.2⟩
      · rw [hR'] at h
        refine (pi_norm_le_iff_of_nonneg (by linarith)).2 ?_
        rintro (k | k)
        · rw [hl]
          exact (a3 _ (mem p hp) h.1 k).trans hY'
        · exact ((congrArg norm (congrFun h.2 k)).le.trans (quarter_min k)).trans y_field_eq)
    (by
      rw [Finset.card_image_of_injOn (hinj.mono fun ζ h => (h_hermite_cond ζ (hS' h)).1)] at hcard
      rwa [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc])
  refine ⟨_, mem p hp, _, mem p' hp', d, fun s => Λ (ζ s), g1, fun a b => ?_, congrArg Λ eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, fun k => integer_null_vector_existence_result ?_,
    existence_bound_lie_auxiliary.mono fun s hs => ⟨hsy _, (hE _).1 hs.1, ((hR' _ _).1 hs.2).1⟩, main_hypotheses_implication_lie_lattice_entry_bounds⟩
  · have : (fun s => Λ (ζ s) a b) = fun s => ∑ j, (B (a, b) j : ℂ) * ζ s j :=
      funext fun s => congrFun (hΛ (ζ s)) (a, b)
    rw [this]
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.fun_mul (analyticAt_pi_iff.1 g2 j)
  · filter_upwards [k, existence_bound_lie_auxiliary] with s a b using hinj ((hR' _ _).1 b.2).2 (h_hermite_cond p (hS' hp)).1 a

theorem vanishing_implies_Q_holds [Fintype ι] {Q : (ι → ℂ) → neighborhood_structure G → Prop} {d₀ : ι → ℤ} {p : neighborhood_structure G} (h : analytic_deformation_condition Q d₀ p) {η : ℝ}
    (hη : 0 < η) : ∃ (T : ℂ → neighborhood_structure G) (d : ℂ → ι → ℂ),
      (∀ a b, DifferentiableOn ℂ (fun t => T t a b) (Metric.ball 0 1)) ∧
      (∀ e, DifferentiableOn ℂ (fun t => d t e) (Metric.ball 0 1)) ∧ T 0 = p ∧ d 0 = (fun e => (d₀ e : ℂ)) ∧
      (∀ j : Fin 2 → ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => d t (j i)) H = 0) ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (T t).IsSymm ∧ (∀ a b, ‖T t a b - p a b‖ < η) ∧ Q (d t) (T t) := by
  obtain ⟨d, T, h1, ha, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  choose H h_alg_indep_apply hH using h7
  have hn : ∀ a b, ∀ᶠ s in 𝓝 (0 : ℂ), ‖T s a b - p a b‖ < η := by
    intro a b
    have := Metric.tendsto_nhds.1 (ha a b).continuousAt.tendsto η hη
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
  refine ⟨fun t => T (r * t), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], fun j => ⟨H (j 0) (j 1), h_alg_indep_apply _ _, fun t ht => ?_⟩, ?_,
    fun t ht => ⟨(hb _ (hm t ht)).2.2.1.1, (hb _ (hm t ht)).2.2.2.2, (hb _ (hm t ht)).2.2.1.2⟩⟩
  · exact (((hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t
      (hl t)).differentiableWithinAt
  · have : (fun i => d (r * t) (j i)) = ![d (r * t) (j 0), d (r * t) (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact (hb _ (hm t ht)).2.2.2.1 _ _
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra kernel_nonzero
    refine hcon ⟨s / r, ?_, fun e => kernel_nonzero ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · simpa only [mul_div_cancel₀ _ hr0] using e

def is_integer_linear_form (φ : (Fin K → ℂ) → ℂ) : Prop := ∃ b : Fin K → ℤ, ∀ ζ, φ ζ = ∑ j, (b j : ℂ) * ζ j

theorem is_integer_linear_form.add {φ ψ : (Fin K → ℂ) → ℂ} (h : is_integer_linear_form φ) (k : is_integer_linear_form ψ) : is_integer_linear_form fun ζ => φ ζ + ψ ζ :=
  let ⟨a, ha⟩ := h
  let ⟨b, hb⟩ := k
  ⟨a + b, fun ζ => by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩

theorem is_integer_linear_form.mul {φ : (Fin K → ℂ) → ℂ} (h : is_integer_linear_form φ) (n : ℤ) : is_integer_linear_form fun ζ => (n : ℂ) * φ ζ :=
  let ⟨a, ha⟩ := h
  ⟨fun j => n * a j, fun ζ => by simp [ha, Finset.mul_sum, mul_assoc]⟩

theorem is_integer_linear_form.sub_2 {φ ψ : (Fin K → ℂ) → ℂ} (h : is_integer_linear_form φ) (k : is_integer_linear_form ψ) : is_integer_linear_form fun ζ => φ ζ - ψ ζ := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

theorem zero_theta_function_analytic_deformation : is_integer_linear_form fun _ : Fin K → ℂ => 0 := ⟨0, by simp⟩

theorem coord_projection (j : Fin K) : is_integer_linear_form fun ζ : Fin K → ℂ => ζ j := ⟨Pi.single j 1, fun ζ => by simp [Pi.single_apply]⟩

theorem finset_sum_theta_function_analytic_deformation {n : Type} (s : Finset n) (φ : n → (Fin K → ℂ) → ℂ) (h : ∀ i, is_integer_linear_form (φ i)) :
    is_integer_linear_form fun ζ => ∑ i ∈ s, φ i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_theta_function_analytic_deformation
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih
end

variable {g r : ℕ}

def small_nats_distinct_mod_p_private (g : ℕ) (S : neighborhood_structure r) : neighborhood_structure (g + r) :=
  Matrix.of fun a b => Fin.addCases (fun _ => 0) (fun i => Fin.addCases (fun _ => 0) (fun j => S i j) b) a

theorem block_embed_top_row_zero (S : neighborhood_structure r) (a : Fin g) (b : Fin (g + r)) : small_nats_distinct_mod_p_private g S (Fin.castAdd r a) b = 0 := by simp [small_nats_distinct_mod_p_private]
theorem block_embed_right_col_zero (S : neighborhood_structure r) (a : Fin (g + r)) (b : Fin g) : small_nats_distinct_mod_p_private g S a (Fin.castAdd r b) = 0 := by
  induction a using Fin.addCases <;> simp [small_nats_distinct_mod_p_private]
theorem block_embed_bottom_right_eq (S : neighborhood_structure r) (i j : Fin r) : small_nats_distinct_mod_p_private g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [small_nats_distinct_mod_p_private]

theorem block_embed_quadratic_form (S : neighborhood_structure r) (u : Fin (g + r) → ℂ) :
    u ⬝ᵥ small_nats_distinct_mod_p_private g S *ᵥ u = ∑ i, ∑ j, u (Fin.natAdd g i) * S i j * u (Fin.natAdd g j) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, block_embed_top_row_zero, block_embed_right_col_zero, block_embed_bottom_right_eq, Finset.mul_sum, mul_assoc]

def tail_2 (T : neighborhood_structure (g + r)) : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun a b => (T (Fin.castAdd r a) (Fin.castAdd r b)).im

structure matrix_structured_properties (c B : ℝ) (T : neighborhood_structure (g + r)) : Prop where
  witt_trunc_lift : T.IsSymm
  re : ∀ a b, |(T a b).re| ≤ B
  lo : ∀ a, c ≤ tail_2 T a a
  off : ∀ a b, c * |tail_2 T a b| ≤ tail_2 T a a
  q : ∀ m : Fin g → ℝ, c * ∑ a, tail_2 T a a * m a ^ 2 ≤ m ⬝ᵥ tail_2 T *ᵥ m
  v : ∃ V : Matrix (Fin g) (Fin r) ℝ, (∀ a j, |V a j| ≤ 1) ∧
    ∀ a j, (T (Fin.castAdd r a) (Fin.natAdd g j)).im = (tail_2 T * V) a j

theorem quadratic_form_lower_bound_theta_function_analytic_deformation {c : ℝ} (hc : 0 < c) (Y : Matrix (Fin g) (Fin g) ℝ) (y : Fin g → ℝ) (hs : Y.IsSymm)
    (hy : ∀ a, 0 ≤ y a) (h1 : ∀ a b, c * |Y a b| ≤ y a) (h2 : ∀ m : Fin g → ℝ, c * ∑ a, y a * m a ^ 2 ≤ m ⬝ᵥ Y *ᵥ m)
    (V : Matrix (Fin g) (Fin r) ℝ) (hV : ∀ a j, |V a j| ≤ 1) (k : ℝ) (hk : 2 * (g * r) / c + 1 ≤ k)
    (m : Fin g → ℝ) (n : Fin r → ℝ) :
    c / 2 * ∑ a, y a * m a ^ 2 + (∑ a, y a + 1) * ∑ j, n j ^ 2 ≤
      m ⬝ᵥ Y *ᵥ m + 2 * (m ⬝ᵥ (Y * V) *ᵥ n) + k * (∑ a, y a + 1) * ∑ j, n j ^ 2 := by
  rw [← mulVec_mulVec]
  have hx : ∀ a, (V *ᵥ n) a ^ 2 ≤ r * ∑ j, n j ^ 2 := fun a => by
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (V a) n).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc ∑ j, V a j ^ 2 ≤ ∑ _j : Fin r, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (sq_le_one_iff_abs_le_one _).2 (hV a j)
      _ = r := by simp
  generalize V *ᵥ n = x at hx
  have hN : 0 ≤ ∑ j, n j ^ 2 := by positivity
  generalize ∑ j, n j ^ 2 = N at hx hN
  have ht : 0 ≤ ∑ a, y a := Finset.sum_nonneg fun a _ => hy a
  have a1 : c * (x ⬝ᵥ Y *ᵥ x) ≤ (∑ a, y a) * (g * (r * N)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    calc _ ≤ ∑ _b : Fin g, y a * (r * N) := Finset.sum_le_sum fun b _ => by
          have bound_iterated : |x a * x b| ≤ r * N := by
            rw [abs_le]
            constructor <;> nlinarith [hx a, hx b, sq_nonneg (x a + x b), sq_nonneg (x a - x b)]
          calc c * (x a * (Y a b * x b)) ≤ c * |Y a b * (x a * x b)| :=
                mul_le_mul_of_nonneg_left ((le_of_eq (by ring)).trans (le_abs_self _)) hc.le
            _ ≤ _ := by
                rw [abs_mul, ← mul_assoc]
                exact mul_le_mul (h1 a b) bound_iterated (abs_nonneg _) (hy a)
      _ = _ := by simp [mul_left_comm]
  have a2 : x ⬝ᵥ Y *ᵥ m = m ⬝ᵥ Y *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  have a3 := (mul_nonneg hc.le (Finset.sum_nonneg fun a _ => mul_nonneg (hy a) (sq_nonneg _))).trans
    (h2 (m + (2 : ℝ) • x))
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, a2] at a3
  have a_le_t_minus_invR_times_J_with_Q : 2 * (g * r) ≤ (k - 1) * c := (div_le_iff₀ hc).1 (by linarith)
  have ackermann_bound_by_A : 2 * (x ⬝ᵥ Y *ᵥ x) ≤ (k - 1) * ((∑ a, y a) * N) := by
    refine le_of_mul_le_mul_left ?_ hc
    nlinarith [mul_le_mul_of_nonneg_right a_le_t_minus_invR_times_J_with_Q (mul_nonneg ht hN)]
  have iterate_ack_four_le_ack_six : 0 ≤ (k - 1) * N := mul_nonneg (by linarith [show 0 ≤ 2 * ((g : ℝ) * r) / c by positivity]) hN
  nlinarith [h2 m]

def scaled_matrix (k : ℕ) (T : neighborhood_structure (g + r)) : ℂ := k * (∑ a, T (Fin.castAdd r a) (Fin.castAdd r a) + Complex.I)

theorem existence_positive_vector {c B : ℝ} (hc : 0 < c) (k : ℕ) (hk : 2 * (g * r) / c + 1 ≤ (k : ℝ)) (T : neighborhood_structure (g + r))
    (h : matrix_structured_properties c B T) (hW : ∀ i j, T (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaled_matrix k T else 0) :
    ∃ y : Fin (g + r) → ℝ, (∀ a, min c 1 ≤ y a) ∧ (∀ a b, |(T a b).im| ≤ ((g + 1) / c + k) * y a) ∧
      ∀ m : Fin (g + r) → ℝ, min (c / 2) 1 * ∑ a, y a * m a ^ 2 ≤ ∑ a, ∑ b, m a * (T a b).im * m b := by
  obtain ⟨V, v1, v2⟩ := h.v
  have y0_in_domain_X : ∀ a, 0 ≤ tail_2 T a a := fun a => hc.le.trans (h.lo a)
  have ht : 0 ≤ ∑ a, tail_2 T a a := Finset.sum_nonneg fun a _ => y0_in_domain_X a
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (scaled_matrix k T).im = k * (∑ a, tail_2 T a a + 1) := by simp [scaled_matrix, tail_2]
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hg0 : (0 : ℝ) ≤ g / c := by positivity
  have hc1 : (0 : ℝ) ≤ 1 / c := by positivity
  have bound_iterated : ∀ a b, |tail_2 T a b| ≤ 1 / c * tail_2 T a a := fun a b => by
    rw [one_div, le_inv_mul_iff₀ hc]
    exact h.off a b
  have k_leq_R_bound : ∀ a j, |(tail_2 T * V) a j| ≤ g / c * tail_2 T a a := fun a j => by
    rw [Matrix.mul_apply]
    calc _ ≤ ∑ _b : Fin g, 1 / c * tail_2 T a a := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun b _ => by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (v1 b j)).trans (bound_iterated a b))
      _ = _ := by simp; ring
  refine ⟨Fin.addCases (fun a => tail_2 T a a) fun _ => ∑ a, tail_2 T a a + 1, fun a => ?_, fun a b => ?_, fun m => ?_⟩
  · induction a using Fin.addCases with
    | left a => simpa using Or.inl (h.lo a)
    | right i => simpa using Or.inr ht
  · rw [add_div]
    induction a using Fin.addCases with
    | left a =>
      simp only [Fin.addCases_left]
      induction b using Fin.addCases with
      | left b => exact (bound_iterated a b).trans (mul_le_mul_of_nonneg_right (by linarith) (y0_in_domain_X a))
      | right j => exact (v2 a j ▸ k_leq_R_bound a j).trans (mul_le_mul_of_nonneg_right (by linarith) (y0_in_domain_X a))
    | right i =>
      simp only [Fin.addCases_right]
      induction b using Fin.addCases with
      | left b =>
        rw [h.witt_trunc_lift.apply, v2]
        have := Finset.single_le_sum (f := fun a => tail_2 T a a) (fun a _ => y0_in_domain_X a) (Finset.mem_univ b)
        exact (k_leq_R_bound b i).trans (mul_le_mul (by linarith) (by linarith) (y0_in_domain_X b) (by linarith))
      | right j =>
        rw [hW]
        split_ifs
        · rw [eval2_homogeneous_scaling_compatible_embedding_lifting, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        · simp only [Complex.zero_im, abs_zero]
          positivity
  · have q := quadratic_form_lower_bound_theta_function_analytic_deformation hc (tail_2 T) _ (by ext a b; simp [tail_2, h.witt_trunc_lift.apply]) y0_in_domain_X h.off h.q V v1 k hk
      (fun a => m (Fin.castAdd r a)) fun j => m (Fin.natAdd g j)
    have e : ∑ a, ∑ b, m a * (T a b).im * m b =
        (fun a => m (Fin.castAdd r a)) ⬝ᵥ tail_2 T *ᵥ (fun a => m (Fin.castAdd r a)) +
        2 * ((fun a => m (Fin.castAdd r a)) ⬝ᵥ (tail_2 T * V) *ᵥ fun j => m (Fin.natAdd g j)) +
        k * (∑ a, tail_2 T a a + 1) * ∑ j, m (Fin.natAdd g j) ^ 2 := by
      have s1 : ∀ i a, T (Fin.natAdd g i) (Fin.castAdd r a) = T (Fin.castAdd r a) (Fin.natAdd g i) :=
        fun i a => h.witt_trunc_lift.apply _ _
      simp only [Fin.sum_univ_add, Finset.sum_add_distrib, s1, v2, hW, apply_ite Complex.im, eval2_homogeneous_scaling_compatible_embedding_lifting,
        Complex.zero_im, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        dotProduct, mulVec, two_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
      generalize (k : ℝ) * (∑ a, tail_2 T a a + 1) = κ
      simp only [Finset.mul_sum, add_assoc]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum]
    refine le_trans ?_ q
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Finset.sum_nonneg fun a _ => mul_nonneg (y0_in_domain_X a) (sq_nonneg _)))
      (mul_le_of_le_one_left (by positivity) (min_le_right _ _))

end theta_series_lie_algebra.galois_descent_framework
