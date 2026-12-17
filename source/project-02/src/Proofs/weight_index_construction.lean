module
public import Proofs.admissible_family
public import Proofs.polynomial_lifting_pointwise
public import Proofs.place_sum_finite_fibers
public import Proofs.valuation_transcendental_degree
public import Proofs.valuation_polynomial_lift
public import Proofs.separating_transcendence_section
public import Proofs.auxiliary_polynomial_cover
public import Proofs.bounded_subring_diophantine_covering
public import Proofs.place_reduction_degree_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private def four_rm_plus_one_minus_one (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def triple_m_plus_genus_term (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def four_m_plus_two (m : ℕ) : ℕ := 4 * m + 2

private def base_plus_e_times_four_rm (r m e : ℕ) : ℕ := four_m_plus_two m + (e + 1) * four_rm_plus_one_minus_one r m

private def difference_of_triple_terms (g r m e : ℕ) : ℕ := 4 * triple_m_plus_genus_term g r m - four_m_plus_two m - base_plus_e_times_four_rm r m e

private theorem difference_bounds_and_identity {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ difference_of_triple_terms g r m e ∧
      difference_of_triple_terms g r m e + four_m_plus_two m + base_plus_e_times_four_rm r m e = 4 * triple_m_plus_genus_term g r m := by
  unfold difference_of_triple_terms base_plus_e_times_four_rm four_m_plus_two triple_m_plus_genus_term four_rm_plus_one_minus_one
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev index_type_for_construction_g (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ fiber_index_type g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def weight_function_on_index {g : ℕ} {Γ : Type} {r m : ℕ} : index_type_for_construction_g g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => four_rm_plus_one_minus_one r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * triple_m_plus_genus_term g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![four_m_plus_two m, base_plus_e_times_four_rm r m e, difference_of_triple_terms g r m e] j

private theorem weight_positivity {g : ℕ} {Γ : Type} {r m : ℕ} (t : index_type_for_construction_g g Γ r m) : 0 < weight_function_on_index t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [weight_function_on_index]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [weight_function_on_index]
  · simp only [weight_function_on_index, four_rm_plus_one_minus_one]; omega
  · simp only [weight_function_on_index, triple_m_plus_genus_term]; omega
  · have := (difference_bounds_and_identity (r := r) e.2).1
    fin_cases j <;> simp [weight_function_on_index, four_m_plus_two, base_plus_e_times_four_rm]
    omega

theorem main_existence_theorem_linear_recurrence_and_polynomial_bounds_3 {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (poly_degree_bound_structure : Type) (_ : Fintype poly_degree_bound_structure) (wt : poly_degree_bound_structure → ℕ) (weight_function_positive_frame_weight_bounds_and_trilinear_estimates : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → poly_degree_bound_structure)
      (weight_eq_four : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → poly_degree_bound_structure) (wt_inf_eq : ∀ j, wt (inf j) = 40)
      (β : tower_data_linear_recurrence_and_polynomial_bounds ⟨g, hg, Γ, base, poly_degree_bound_structure, wt, weight_function_positive_frame_weight_bounds_and_trilinear_estimates, sec, weight_eq_four, inf, wt_inf_eq⟩) (basis : fiber_index_type g → poly_degree_bound_structure)
      (wt_basis_eq_index : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        graph_data_with_weight_condition.admissible_data_condition_linear_recurrence_and_polynomial_bounds ⟨⟨g, hg, Γ, base, poly_degree_bound_structure, wt, weight_function_positive_frame_weight_bounds_and_trilinear_estimates, sec, weight_eq_four, inf, wt_inf_eq⟩, β, basis, wt_basis_eq_index⟩ := by
  classical
  let σ : hyperbolic_graph_data := ⟨g, hg, Γ, base, index_type_for_construction_g g Γ r m, weight_function_on_index, weight_positivity, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : tower_data_linear_recurrence_and_polynomial_bounds σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := triple_m_plus_genus_term g r m
      eta := .inr (.inr (.inr (.inl ())))
      wt_eta_eq := by change four_rm_plus_one_minus_one r m + 1 = _; unfold four_rm_plus_one_minus_one; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      weight_zero_below_threshold := fun _ _ => rfl
      poly_degree_bound_4 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      weight_eq_four_m := fun _ => rfl
      poly_degree_bound_2 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      weight_sum_eq := fun _ e => (difference_bounds_and_identity e.2).2 }
  have aux : ∀ l, β.index_to_element_map l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.poly_degree_bound_structure, σ.h_weight_5, σ.wt, σ.weight_function_positive_frame_weight_bounds_and_trilinear_estimates, σ.s, σ.weight_eq_four, σ.inf, σ.wt_inf_eq, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (difference_bounds_and_identity e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.height_one_spectrum_place_property {g d : ℕ} (hg : 2 ≤ g) {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} (hX : X.coprime_to_exceptional_primes (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g)) {J : ℝ}
    {e : Fin (basis_count_formula g d) → X.K} (he : X.generating_condition_with_local J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : bounded_by_Q g d, X.local_covering_condition_linear_recurrence_and_polynomial_bounds e (X.place l hl) la la' ∧ (∃ G, X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) ∧
      ∃ G, X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have cone_satisfaction := (X.place l hl).good
  have h_cast_ne_zero : ∀ a, (X.place l hl).reduction.section_membership_condition X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.kahler_span l hl 4
    rw [← he.integral_span_eq l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.section_membership_condition X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (basis_count_formula g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.kahler_span l hl 4 := hf
    rw [← he.integral_span_eq l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ genus_2 X.convex_closure X.L := by rw [X.v_rank_eq_g]; exact hg
  have h_deformation := cone_satisfaction.span_of_normalized_basis_equals_ideal hx hz (n := 4) (by norm_num) hg2 h_cast_ne_zero hgen
  have hgb : genus_2 (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation (X.place l hl).reduction_type = g := cone_satisfaction.v_rank_eq_g.symm.trans X.v_rank_eq_g
  have hA : (((4 : ℕ) : ℤ) • finsupp_valuation (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation
      ((X.place l hl).reduction.reduce_element (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (minimal_polynomial_degree_and_separability hz.frobenius_coeffs).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * genus_2 (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation (X.place l hl).reduction_type + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, h_move_eq_2, -⟩ :=
    two_auxiliary_polynomials_cover_all hA hg' (geometric_setup_linear_recurrence_and_polynomial_bounds.place_reduction_degree_bound hX hl) le_rfl h_deformation
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', h_move_eq_2⟩,
    geometric_setup_linear_recurrence_and_polynomial_bounds.place_reduction_existence he hl hG, geometric_setup_linear_recurrence_and_polynomial_bounds.place_reduction_existence he hl hG'⟩

theorem uniform_size_to_vanishing_transfer {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : graph_data_with_weight_condition), s.σ.g = g → s.admissible_data_condition_linear_recurrence_and_polynomial_bounds → ∀ (Ω : Type) (V : admissible_family_structure s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).integrality_condition_matrix_quadratic_forms_3 (δ * V.J o))
    {Ω : Type} (X : Ω → geometric_setup_linear_recurrence_and_polynomial_bounds g d) (J : Ω → ℝ) (e : ∀ o, Fin (basis_count_formula g d) → (X o).K)
    (hX : ∀ o, (X o).coprime_to_exceptional_primes (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g)) (left_kernel_of_one_minus_eps : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).generating_condition_with_local (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).integrality_condition_matrix_quadratic_forms_3 (δ * J o) := by
  classical
  have j_squared_eq_neg_one : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).size_L_at_least_one.trans (left_kernel_of_one_minus_eps o))
  have hcov : ∀ o, ∃ (la la' : bounded_by_Q g d) (G G' : (X o).F[X][Y]), (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G ∧
      (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la' G' ∧ (X o).ratio_set_condition (e o) la la' G G' ∧
      ∀ P : place_type_measure_minkowski_constructions (X o).convex_closure (X o).L,
        P.to_fin_conversion (algebraMap (X o).K (X o).L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0)) + (X o).scaled_generator_x P ≤ 1 :=
    fun o => geometric_setup_linear_recurrence_and_polynomial_bounds.exists_finset_satisfying hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ bounded_by_Q g d → bounded_by_Q g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) (la o) G)
  let exponential_weight_set : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (iterated_eval_sequence (2 * (8 * g - 8) ^ 2)
      (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ bounded_by_Q g d → bounded_by_Q g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => exponential_weight_set o i = exponential_weight_set o j)
  refine uniform_radius_finite_fibers key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).integrality_condition_matrix_quadratic_forms_3 (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (j_squared_eq_neg_one o)))) ?_
  rintro ⟨γ₀, lattice_vector_bound⟩
  by_cases kernel_nonzero : ∃ o, key o = (γ₀, lattice_vector_bound)
  swap
  · exact ⟨1, one_pos, fun o ho => (kernel_nonzero ⟨o, ho⟩).elim⟩
  obtain ⟨orthogonal_pair_l, h_basic_proj⟩ := kernel_nonzero
  obtain ⟨r, first, first_map_eq⟩ := equivalence_class_representatives lattice_vector_bound
  have h_key_determines_gamma : ∀ o, key o = (γ₀, lattice_vector_bound) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, lattice_vector_bound) → ∀ i j, lattice_vector_bound i j ↔ exponential_weight_set o i = exponential_weight_set o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have norm_inv_two_real_le_one : 2 ≤ r := by
    obtain ⟨-, cubic_diophantine_bound_for_helper_fn⟩ := first_map_eq _ (exponential_weight_set orthogonal_pair_l) (hpat orthogonal_pair_l h_basic_proj)
    obtain ⟨k₀, hk₀⟩ := cubic_diophantine_bound_for_helper_fn (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := cubic_diophantine_bound_for_helper_fn (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [exponential_weight_set] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨poly_degree_bound_structure, _, wt, weight_function_positive_frame_weight_bounds_and_trilinear_estimates, sec, weight_eq_four, inf, wt_inf_eq, β, basis, wt_basis_eq_index, beta_is_root, h_le_min, h_generic⟩ :=
    main_existence_theorem_linear_recurrence_and_polynomial_bounds_3 hg (Fin 2 ⊕ bounded_by_Q g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : graph_data_with_weight_condition := ⟨⟨g, hg, Fin 2 ⊕ bounded_by_Q g d, Sum.inl, poly_degree_bound_structure, wt, weight_function_positive_frame_weight_bounds_and_trilinear_estimates, sec, weight_eq_four, inf, wt_inf_eq⟩, β, basis,
    wt_basis_eq_index⟩
  have eventually_near_zero_2 : ∀ o : {o // key o = (γ₀, lattice_vector_bound)}, ∃ C : global_covering_structure (s := s) γ₀ (X o.1) (e o.1),
      C.π = iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) (G o.1))) ∧
        C.a = fun k => exponential_weight_set o.1 (first (Fin.cast beta_is_root k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, cubic_diophantine_bound_for_helper_fn⟩ := first_map_eq _ (exponential_weight_set o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : global_covering_structure (s := s) γ' (X o) (e o),
        C.π = iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) (G o))) ∧
          C.a = fun k => exponential_weight_set o (first (Fin.cast beta_is_root k)) from H γ₀ (h_key_determines_gamma o ho)
    rintro _ rfl
    refine geometric_setup_linear_recurrence_and_polynomial_bounds.main_covering_construction (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) h_le_min (beta_is_root ▸ norm_inv_two_real_le_one)
      (hinj.comp (Fin.cast_injective beta_is_root)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := cubic_diophantine_bound_for_helper_fn (Fin.castAdd 2 i)
      refine ⟨Fin.cast beta_is_root.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.height_one_spectrum_place_property hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C c_choice degree_upper_bound using eventually_near_zero_2
  obtain ⟨rank_bound_condition_rank_bound_group_action, -, -, approx_comap_prop⟩ := existence_monic_polynomial_family (X := fun o : {o // key o = (γ₀, lattice_vector_bound)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).tobounded_generation_structure)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [h_key_determines_gamma o.1 o.2] at h; exact h)
  have h_order_monotone : ∀ o : {o // key o = (γ₀, lattice_vector_bound)}, G o.1 = rank_bound_condition_rank_bound_group_action.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) := fun o => by
    have h' : (X o.1).good_polynomial_condition_diophantine_approximation_bounds_5 (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [h_key_determines_gamma o.1 o.2] at h'
    exact h'.poly_c_g_satisfies_condition.unique_2 (approx_comap_prop o).poly_c_g_satisfies_condition
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, lattice_vector_bound)} =>
      (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) (G o.1))).coeff i) ∈
        bounded_subring_linear_recurrence_and_polynomial_bounds (fun o : {o // key o = (γ₀, lattice_vector_bound)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert bounded_subring_linear_recurrence_and_polynomial_bounds.polynomial_coeff_in_family (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) rank_bound_condition_rank_bound_group_action) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [h_order_monotone o, resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds]
  obtain ⟨h_monic_poly, hvb⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.monic_poly_recur_in_family
    (fun o : {o // key o = (γ₀, lattice_vector_bound)} => reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).monic_degree_of_transformed_poly hg).1) (fun o => ((hG o.1).monic_degree_of_transformed_poly hg).2) hBc
  let V : admissible_family_structure s d {o // key o = (γ₀, lattice_vector_bound)} :=
    { clamped_quantized_step := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => left_kernel_of_one_minus_eps o.1
      admissible := fun o => he o.1
      aeval_mem_iff_coeff_mem := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, lattice_vector_bound)} =>
            (iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [c_choice o]
        rw [h]
        exact h_monic_poly i
      scaled_element_in_ring := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, lattice_vector_bound)} => exponential_weight_set o.1 (first (Fin.cast beta_is_root k)) :=
          funext fun o => by rw [degree_upper_bound o]
        rw [h]
        generalize first (Fin.cast beta_is_root k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [exponential_weight_set] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, lattice_vector_bound)} => exponential_weight_set o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, lattice_vector_bound)} => exponential_weight_set o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [exponential_weight_set]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, lattice_vector_bound)} => exponential_weight_set o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, lattice_vector_bound)} => exponential_weight_set o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [exponential_weight_set]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl h_generic _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
