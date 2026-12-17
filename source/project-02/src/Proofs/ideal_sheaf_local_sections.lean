module
public import Proofs.geometric_height_statements
public import Proofs.norm_height_bounds
public import Proofs.number_field_norm_bound
public import Proofs.germ_regularity_locus

@[expose] public section

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.implication_single_b
open proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.implication_single_b

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem weight_norm_sum_bound (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have house_pow_le_pow_house : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc house_pow_le_pow_house)

private theorem bound_product_le_bound_total (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (weight_bound_le_product hL w (N i) j).trans (weight_bound_le_product hL w (fun i => ∏ j, N i j) i)

private theorem sup_norm_linear_combination_bound (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) {n m : ℕ} (u : Fin n → F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, bound_pow_mul hL, mul_assoc]
  refine weight_norm_sum_bound hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem log_bound_product_inequality (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have kernel_nonzero : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (kernel_nonzero A) (kernel_nonzero B)) (kernel_nonzero B'),
    Real.log_mul (kernel_nonzero A) (kernel_nonzero B)]
  have log_nonneg_bound := Real.log_nonneg (hb B)
  have log_nonneg_8 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have h_diag_im_lower_bound : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (kernel_nonzero B) h_diag_im_lower_bound.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (kernel_nonzero B') hpos.ne']
      exact Real.log_le_log h_diag_im_lower_bound h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem ideal_sheaf_data_section_in_ideal {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : generates_ideal_on_affine_open Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ stalk_ideal_membership Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(stalk_image_subring x).one_mem, (stalk_image_subring x).zero_mem]

private theorem ideal_sheaf_section_in_ideal {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ stalk_ideal_membership Y x) :
    formally_rational_at_point x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem monomials_span_adjoin {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : generates_ideal_on_affine_open Y U h) (hh' : generates_ideal_on_affine_open Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, formally_rational_at_point x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (ideal_sheaf_data_section_in_ideal hh hx i)
  exact ⟨C, hC, hsum⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.implication_single_b

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.implication_single_b bounded_height_framework.distance_completeness.geometric_height_bound_statements.implication_single_b

theorem ideal_sheaf_data_main_result : implication_single_b := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases kernel_nonzero : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ kernel_nonzero⟩
  choose galois_descent_condition_descent_approximation_framework iterate_99 hx sum_x_coords commutator_defect_with_ab hxU hhx htx h_descent_approx using hW
  have h_deg : ∀ x, ∃ (C : Fin n → Fin (iterate_99 x) → V.K) (D : Fin (iterate_99 x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, formally_rational_at_point x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, formally_rational_at_point x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases h_x_in_u : x ∈ U.1
    · obtain ⟨C, hC⟩ := monomials_span_adjoin hh (hhx x) h_x_in_u (hxU x)
      obtain ⟨D, hD⟩ := monomials_span_adjoin (hhx x) hh (hxU x) h_x_in_u
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h_x_in_u⟩
  choose C D hCD using h_deg
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (galois_descent_condition_descent_approximation_framework x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, formally_rational_at_point y (C x i j)) ∧ ∀ j i, formally_rational_at_point y (D x j i)) := by
    intro x
    by_cases h_x_in_u : x ∈ U.1
    · obtain ⟨O₁, h₁, h_gaussian_2⟩ := regularity_locus_is_open_local (fun p : Fin n × Fin (iterate_99 x) => C x p.1 p.2)
        fun p => (hCD x h_x_in_u).1.1 p.1 p.2
      obtain ⟨O₂, h₂, h_open_embedding⟩ := regularity_locus_is_open_local (fun p : Fin (iterate_99 x) × Fin n => D x p.1 p.2)
        fun p => (hCD x h_x_in_u).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (galois_descent_condition_descent_approximation_framework x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => h_gaussian_2 y hy.1.1 (i, j), fun j i => h_open_embedding y hy.1.2 (j, i)⟩⟩
    · exact ⟨(galois_descent_condition_descent_approximation_framework x).1, hxU x, le_rfl, fun h' => absurd h' h_x_in_u⟩
  choose O h_x_ne_zero h_preimage_compl h_open_bound_2 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, house_pow_le_pow_house⟩ := affine_cover_with_local_data U O kernel_nonzero fun x _ => h_x_ne_zero x
  obtain ⟨M, hM⟩ := number_field_norm_bound_weight_norm_bounds hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have chart_scheme : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → formally_rational_at_point y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F), P.pt ∈ U.1 →
        formally_rational_at_point P.pt f → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.gen_element_of_index_schanuel_main_existence (g a)) →
          w.norm (P.gen_element_of_index_schanuel_main_existence f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := house_pow_le_pow_house a f hf
    exact bounded_norm_of_height_conditions hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have h_formally_rational_2 : ∀ x (j : Fin (sum_x_coords x)), ∀ y ∈ (galois_descent_condition_descent_approximation_framework x).1, formally_rational_at_point y (commutator_defect_with_ab x j) := fun x j =>
    (htx x (commutator_defect_with_ab x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT h_meet_step using fun a (j : Fin (sum_x_coords (xa a))) =>
    chart_scheme a (commutator_defect_with_ab (xa a) j) fun y _ hy => h_formally_rational_2 _ j y (h_preimage_compl _ hy)
  choose height_difference h_n_ne_zero_2 using fun a (i : Fin n) (j : Fin (iterate_99 (xa a))) =>
    chart_scheme a (C (xa a) i j) fun y _ hy => (h_open_bound_2 _ (hxa a) y hy).1 i j
  choose number_field_height_bounds_2 h_nonneg_product_9 using fun a (j : Fin (iterate_99 (xa a))) (i : Fin n) =>
    chart_scheme a (D (xa a) j i) fun y _ hy => (h_open_bound_2 _ (hxa a) y hy).2 j i
  choose cross_ratio_def h_cross_ratio using fun a => h_descent_approx (xa a) (∏ j, NT a j)
  refine ⟨∏ a, cross_ratio_def a * (2 ^ iterate_99 (xa a) * ∏ i, ∏ j, height_difference a i j) * (2 ^ n * ∏ j, ∏ i, number_field_height_bounds_2 a j i),
    fun F _ _ _ P w h_product_bound_4 h_diag h_bound_56 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_product_bound_4 h_bound_56
  have hga : regular_and_invertible P.pt (g a) := by
    refine P.evaluation_nonzero_iff_valuation.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have h_prime_ideal : P.pt ∈ O (xa a) := (hreg a P.pt h_product_bound_4).2.2 hga
  have hPx : P.pt ∈ (galois_descent_condition_descent_approximation_framework (xa a)).1 := h_preimage_compl _ h_prime_ideal
  have applied_3 := h_cross_ratio a F P w hPx h_diag fun j =>
    (h_meet_step a j F P w h_product_bound_4 (h_formally_rational_2 _ j _ hPx) h_bound_56 ha).trans (weight_bound_le_product hL w (NT a) j)
  have h_intro_13 := (h_open_bound_2 _ (hxa a) _ h_prime_ideal).1
  have h_divisor_2 := (h_open_bound_2 _ (hxa a) _ h_prime_ideal).2
  have h_bound_2 : ∀ i, formally_rational_at_point P.pt (h i) := fun i =>
    ideal_sheaf_section_in_ideal (ideal_sheaf_data_section_in_ideal hh h_product_bound_4 i)
  have rational_at_pt : ∀ j, formally_rational_at_point P.pt (hx (xa a) j) := fun j =>
    ideal_sheaf_section_in_ideal (ideal_sheaf_data_section_in_ideal (hhx _) hPx j)
  have h₁ := sup_norm_linear_combination_bound hL w (fun i => P.gen_element_of_index_schanuel_main_existence (h i)) (fun j => P.gen_element_of_index_schanuel_main_existence (hx (xa a) j))
    (fun i j => P.gen_element_of_index_schanuel_main_existence (C (xa a) i j)) (∏ i, ∏ j, height_difference a i j)
    (fun i j => (h_n_ne_zero_2 a i j F P w h_product_bound_4 (h_intro_13 i j) h_bound_56 ha).trans (bound_product_le_bound_total hL w (height_difference a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, valuation_additive_on_ideal P _ fun j => (stalk_image_subring P.pt).mul_mem (h_intro_13 i j) (rational_at_pt j)]
      exact Finset.sum_congr rfl fun j _ => P.place_evaluation_multiplicative (h_intro_13 i j) (rational_at_pt j)
  have h₂ := sup_norm_linear_combination_bound hL w (fun j => P.gen_element_of_index_schanuel_main_existence (hx (xa a) j)) (fun i => P.gen_element_of_index_schanuel_main_existence (h i))
    (fun j i => P.gen_element_of_index_schanuel_main_existence (D (xa a) j i)) (∏ j, ∏ i, number_field_height_bounds_2 a j i)
    (fun j i => (h_nonneg_product_9 a j i F P w h_product_bound_4 (h_divisor_2 j i) h_bound_56 ha).trans (bound_product_le_bound_total hL w (number_field_height_bounds_2 a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, valuation_additive_on_ideal P _ fun i => (stalk_image_subring P.pt).mul_mem (h_divisor_2 j i) (h_bound_2 i)]
      exact Finset.sum_congr rfl fun i _ => P.place_evaluation_multiplicative (h_divisor_2 j i) (h_bound_2 i)
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ w.bound (cross_ratio_def a * (2 ^ iterate_99 (xa a) * ∏ i, ∏ j, height_difference a i j) * (2 ^ n * ∏ j, ∏ i, number_field_height_bounds_2 a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (log_bound_product_inequality hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) applied_3 h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le house_one_le_one_house_function_and_theta_polynomials) (weight_bound_le_product hL w
      (fun a => cross_ratio_def a * (2 ^ iterate_99 (xa a) * ∏ i, ∏ j, height_difference a i j) * (2 ^ n * ∏ j, ∏ i, number_field_height_bounds_2 a j i)) a))

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
