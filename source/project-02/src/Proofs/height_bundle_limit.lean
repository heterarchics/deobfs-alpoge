import Proofs.complexity_height_bounds
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

open NumberField

structure data_bundle_height_bound_main_theorems (g n n₀ n₁ N L₁ J m s r n' : ℕ) (A₀ : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ) : Type 1 where
  (F K E : Type)
  [i₁ : Field F]
  [i₂ : Algebra F dual_algebraic_closure_Q]
  [i₃ : Field K]
  [i₄ : Algebra dual_algebraic_closure_Q K]
  [i₅ : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
  [i₆ : Field E]
  [i₇ : NumberField E]
  [h_computable_3 : Algebra E dual_algebraic_closure_Q]
  C : integral_data F K n
  X : Frame dual_algebraic_closure_Q K
  b : Fin s → dual_algebraic_closure_Q
  e : ∀ w, Fin (dim g w) → K
  u : Fin r → Fin s → dual_algebraic_closure_Q
  T : Ext E
  c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) dual_algebraic_closure_Q
  q : Fin g → dual_algebraic_closure_Q
  (h V y l : ℝ)
  fixed : frame_branch_basis_condition g n₀ n₁ N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)
  construction_for_polynomial_evaluation : singular_system_condition p b u
  hc : ∀ ν, q ν ≠ 0 ∧ ∀ w ∈ weight_set n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (c ν w i) ≤ h
  hq : ht q ≤ h
  hu : ∀ a, ht (u a) ≤ h
  upper : ∀ A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    ∀ D : geometric_setup_linear_recurrence_and_polynomial_bounds dual_algebraic_closure_Q K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.frame_data_conditions →
        D.color_count.weight_predicate (algebraMap E dual_algebraic_closure_Q).fieldRange ∧ (finite_support_adelic_weight T (fun v => D.color_count.final_bound_expression J v) →
          T.sum_phi (fun v => D.color_count.final_bound_expression J v) + l ≤ m * (m - 1) / 2 * y + finrank ℚ E * V)

attribute [instance] data_bundle_height_bound_main_theorems.i₁ data_bundle_height_bound_main_theorems.i₂ data_bundle_height_bound_main_theorems.i₃ data_bundle_height_bound_main_theorems.i₄ data_bundle_height_bound_main_theorems.i₅ data_bundle_height_bound_main_theorems.i₆ data_bundle_height_bound_main_theorems.i₇ data_bundle_height_bound_main_theorems.h_computable_3

abbrev auxiliary_structure_hensel_lift_main_2 (g n n₀ n₁ s r : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) ⊕ Fin g ⊕
  (Σ x : Fin g × weight_set n₀ n₁, Fin (dim g x.2) × Fin (dim g x.2))

variable {g n n₀ n₁ N L₁ J m s r n' : ℕ} {A₀ : ℝ} {p : Fin n' → MvPolynomial (Fin s) ℤ}

def data_bundle_height_bound_main_theorems.a (c : data_bundle_height_bound_main_theorems g n n₀ n₁ N L₁ J m s r n' A₀ p) : auxiliary_structure_hensel_lift_main_2 g n n₀ n₁ s r → dual_algebraic_closure_Q :=
  Sum.elim (fun t => c.C.G.coeff (box t)) <| Sum.elim c.b <| Sum.elim (fun t => c.u t.1 t.2) <| Sum.elim c.q
    fun t => c.c t.1.1 t.1.2 t.2.1 t.2.2

theorem data_bundle_height_bound_main_theorems.height_bound_of_coefficients (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (hj : prime_sum_bounded_measurable) (hA : 0 ≤ A₀) (c : data_bundle_height_bound_main_theorems g n n₀ n₁ N L₁ J m s r n' A₀ p) :
    0 ≤ c.h ∧ 0 ≤ c.C.H ∧ ht c.a ≤ Fintype.card (auxiliary_structure_hensel_lift_main_2 g n n₀ n₁ s r) * ((A₀ + 1) * (c.C.H + 1 + c.h)) := by
  have h0 : 0 ≤ c.h := (ht_nonneg_height_degree_bounds_3 hp _).trans c.hq
  have h1 : 0 ≤ c.C.H := ht_nonneg_height_degree_bounds_3 hp _
  have h2 : 0 ≤ A₀ * (c.C.H + 1) := by positivity
  have h3 : 0 ≤ A₀ * c.h := by positivity
  refine ⟨h0, h1, hj _ _ _ ?_⟩
  rintro (t | t | t | t | t)
  · have := (height_one_height_bound_algebraic_independence hp (fun t => c.C.G.coeff (box t)) t).trans (height_coefficient_bound_main_conjecture_and_valuation_frame hp c.C box).2
    exact this.trans (by nlinarith)
  · exact ((height_one_height_bound_algebraic_independence hp c.b t).trans c.hb).trans (by nlinarith)
  · exact ((height_one_height_bound_algebraic_independence hp (c.u t.1) t.2).trans (c.hu t.1)).trans (by nlinarith)
  · exact ((height_one_height_bound_algebraic_independence hp c.q t).trans c.hq).trans (by nlinarith)
  · exact ((height_one_height_bound_algebraic_independence hp (c.c t.1.1 t.1.2 t.2.1) t.2.2).trans (((c.hc t.1.1).2 _ t.1.2.2).2 _)).trans (by nlinarith)

theorem limit_bound_quadratic (sp : ultraproduct_transfer_framework.entropy_admissibility) (ta : trivial_square_zero_spec) (instance_schmidt_bass_valuation_theory_3 : ultraproduct_pushforward_property) (property_downward : bounded_to_subring) (bound_monotone_exponent : le_pow_two) (bu : analytic_inequality_bounds) {A : ℕ}
    (hn : main_property_statement g n₀ n₁ A) (hm : 2 ≤ m) (hL : (N + 1) ^ 2 ≤ L₁) (U : Ultrafilter ℕ)
    (c : ℕ → data_bundle_height_bound_main_theorems g n n₀ n₁ N L₁ J m s r n' A₀ p) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ i in U,
      (c i).l ≤ m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * ((c i).V + (ε * ht (c i).a + C)) := by
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.sieve_bilinear_field ℕ U dual_algebraic_closure_Q (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (auxiliary_structure_hensel_lift_main_2 g n n₀ n₁ s r) (fun t i => (c i).a t) (fun i => (c i).C.half_module)
    fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := box_surjective μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := alg_closed_char_zero_with_transcendental_ext.h_alg_closed F₀
  let b₀ : Fin s → k₀ := fun j => a₀ (.inr (.inl j))
  let u₀ : Fin r → Fin s → k₀ := fun a j => a₀ (.inr (.inr (.inl (a, j))))
  let q₀ : Fin g → k₀ := fun ν => a₀ (.inr (.inr (.inr (.inl ν))))
  let c₀ : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k₀ := fun ν w i j =>
    if h : w ∈ weight_set n₀ n₁ then a₀ (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (b₀ j)) = (c i).b ∧
      (fun a j => φ i (u₀ a j)) = (c i).u ∧ (fun ν => φ i (q₀ ν)) = (c i).q ∧ (fun t => φ i (a₀ t)) = (c i).a ∧
      ∀ ν, ∀ w ∈ weight_set n₀ n₁, (c₀ ν w).map (φ i) = (c i).c ν w := hz.mono fun i h =>
    ⟨funext h.1, funext fun j => h.2 _, funext fun a => funext fun j => h.2 _, funext fun ν => h.2 _, funext h.2,
      fun ν w hw => by ext x y; simp only [c₀, dif_pos hw]; exact h.2 _⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := bound_monotone_exponent ℕ U k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl g n₀ n₁ N N z₀ s b₀ (fun i => (c i).X) (fun i => (c i).e)
    (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨h_bound_result_2, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties ℕ U k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl
  obtain ⟨M, M', M₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := bu k₀ F₀ g n₀ n₁ m s r N N _ L₁ z₀ X₀ b₀ e₀ u₀ hf hm
    (existence_bound_main_conjecture_and_valuation_frame hf.card m).1 ((existence_bound_main_conjecture_and_valuation_frame hf.card m).2 _ hL) A q₀ c₀ fun ν => by
      refine ⟨fun h0 => ?_, fun w hw h0 => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (he.and hl.const.zero_2).exists
        exact ((c i).hc ν).1 (by rw [← congrFun h1.2.2.2.1 ν, h0, h2])
      · obtain ⟨i, h1, h2, h3⟩ := (he.and (hl.const.zero_2.and (hl.const.det (c₀ ν w)))).exists
        exact (((c i).hc ν).2 w hw).1 (by rw [← h1.2.2.2.2.2 ν w hw, ← h3, h0, h2])
  set D₀ : geometric_setup_linear_recurrence_and_polynomial_bounds k₀ F₀ ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ :=
    ⟨X₀, b₀, u₀, q₀, fun ν w i => ∑ j, c₀ ν w i j • e₀ w j, f, f₁, Q, Q', Q₁⟩ with h_eventually_2
  have hG : ∀ᶠ i in U, ∀ ν, ∀ w ∈ weight_set n₀ n₁, ∀ x,
      Φ i (∑ j, c₀ ν w x j • e₀ w j) = ∑ j, φ i (c₀ ν w x j) • Φ i (e₀ w j) :=
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w _ => eventually_all.mpr fun x => structure_good_function.bounded_hull hl _ _
  have key : ∀ᶠ i in U, (D₀.color_count.map (φ i)).weight_predicate (algebraMap (c i).E dual_algebraic_closure_Q).fieldRange ∧
      (finite_support_adelic_weight (c i).T (fun v => (D₀.color_count.map (φ i)).final_bound_expression J v) → (c i).T.sum_phi (fun v => (D₀.color_count.map (φ i)).final_bound_expression J v) + (c i).l ≤
        m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * (c i).V) := by
    filter_upwards [instance_schmidt_bass_valuation_theory_3 ℕ U k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl X₀ (fun i => (c i).X) h_bound_result_2 (hx.mono fun _ h => h.1) hσ _ D₀ rfl hD, he, hx,
      hG] with i h1 h2 h3 h4
    obtain ⟨h5, reduction_coordinate_height_dichotomy⟩ := (D₀.push (c i).X (φ i) (Φ i) (h_bound_result_2 i)).swap (fun ν w x => ∑ j, (c i).c ν w x j • (c i).e w j)
      (fun ν w hw => funext fun x => by
        refine Eq.trans ?_ (h4 ν w hw x).symm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h2.2.2.2.2.2 ν w hw, h3.2 w hw j]
        rfl) h1.1
    rw [← h1.2, ← reduction_coordinate_height_dichotomy]
    refine (c i).upper A M M' M₁ σ σ' σ₁ (fun j => Φ i (f j)) (fun j => Φ i (f₁ j)) (fun j => h_bound_result_2 i (Q j))
      (fun j => h_bound_result_2 i (Q' j)) (fun j => h_bound_result_2 i (Q₁ j)) _ ?_ h5
    rw [← h2.2.1, ← h2.2.2.1, ← h2.2.2.2.1]
    rfl
  have htan : singular_system_condition p b₀ u₀ := by
    obtain ⟨i, h1, h2⟩ := (he.and ((ta k₀ s r n' p b₀ u₀).2 ℕ dual_algebraic_closure_Q U φ hl.const)).exists
    exact h2.mp (by rw [h1.2.1, h1.2.2.1]; exact (c i).construction_for_polynomial_evaluation)
  obtain ⟨C, Z, morphism_evaluation_at_points, hC⟩ := property_downward ℕ U k₀ φ _ a₀ hl.const halg _ F₀ D₀ J n' p _ hD hn htan
    (solution_data_main_conjecture_and_valuation_frame.limit_preserves_integrality hl.const (fun i => (algebraMap (c i).E dual_algebraic_closure_Q).fieldRange) _ (key.mono fun _ h => h.1)) ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, key, he, (eventually_all_finset Z).mpr fun x hx => (hl.const.ultraproduct_subfield_mem_iff _ x).mp (morphism_evaluation_at_points hx)]
    with i h1 h2 h3 h4
  obtain ⟨h5, reduction_coordinate_height_dichotomy⟩ := h1 (c i).E (c i).T h4
  have h7 := h2.2 h5
  rw [h3.2.2.2.2.1] at reduction_coordinate_height_dichotomy
  linarith

theorem finish (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (sp : ultraproduct_transfer_framework.entropy_admissibility) (ta : trivial_square_zero_spec) (instance_schmidt_bass_valuation_theory_3 : ultraproduct_pushforward_property) (property_downward : bounded_to_subring) (j_surjective : prime_sum_bounded_measurable)
    (reverse_zero_set_lift : high_rank_index_type) (bound_monotone_exponent : le_pow_two) (bu : analytic_inequality_bounds) (mv_poly_add_coeff : permutation_agreement_data) : existence_of_constant_A2 := by
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε
  by_cases hL : (N + 1) ^ 2 ≤ L₁
  swap
  · exact ⟨0, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V _ h => absurd h hL⟩
  have main : ∃ A₂ : ℝ, ∀ c : data_bundle_height_bound_main_theorems g n n₀ n₁ N L₁ J m s (s - n') n' A₀ p,
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) + A₂ + ε * c.h) := by
    by_contra hc
    push Not at hc
    choose c hc using fun i : ℕ => hc i
    set κ : ℝ := Fintype.card (auxiliary_structure_hensel_lift_main_2 g n n₀ n₁ s (s - n')) * (A₀ + 1) with hκ
    have h_nonneg_expression : 0 ≤ κ := by positivity
    obtain ⟨C, hC⟩ := limit_bound_quadratic sp ta instance_schmidt_bass_valuation_theory_3 property_downward bound_monotone_exponent bu hn hm hL (hyperfilter ℕ) c (ε / (κ + 1)) (by positivity)
    obtain ⟨i, h1, h2⟩ := (hC.and (hyperfilter_nat_eventually_ge C)).exists
    obtain ⟨h3, h4, h5⟩ := (c i).height_bound_of_coefficients hp j_surjective hA
    rw [← mul_assoc, ← hκ] at h5
    have reduction_coordinate_height_dichotomy : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1 + (c i).h) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5.trans (by nlinarith)) hε.le
    have h7 : (finrank ℚ (c i).E : ℝ) * ((c i).V + (ε / (κ + 1) * ht (c i).a + C)) ≤
        finrank ℚ (c i).E * ((c i).V + ε * ((c i).C.H + 1) + i + ε * (c i).h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hc i]
  obtain ⟨A₂, h⟩ := main
  refine ⟨A₂, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf _ hV hb hs f h_deformation => ?_⟩
  obtain rfl : r = s - n' := by have := hs.1; omega
  have scaled_transcendence_basis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim dual_algebraic_closure_Q K X m (hf.genus_2 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, h_deformation⟩
    rw [Set.finrank, h_deformation, h3 hm, hf.genus_2, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := mv_poly_add_coeff dual_algebraic_closure_Q K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (existence_bound_main_conjecture_and_valuation_frame hf.card m).1
    ((existence_bound_main_conjecture_and_valuation_frame hf.card m).2 _ hL) f f₁ scaled_transcendence_basis hV.1
  refine ⟨Z' ∪ Z, fun E _ _ _ T c q h' y l morphism_evaluation_at_points hc hq hu hy hl hvol hinf hfin => ?_⟩
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.sum_phi y, T.sum_phi l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩
  · have := (algebraMap E dual_algebraic_closure_Q).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_open_cover_2
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E dual_algebraic_closure_Q).fieldRange (fun a ha => morphism_evaluation_at_points a (Finset.mem_union_left _ ha)) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_open_cover_2
    subst hD
    have h4 := reverse_zero_set_lift E T ⟨g, n₀, n₁, A, m, s, s - n', M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_open_cover_2
      le_rfl scaled_transcendence_basis hV (fun a ha => morphism_evaluation_at_points a (Finset.mem_union_right _ ha)) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup
