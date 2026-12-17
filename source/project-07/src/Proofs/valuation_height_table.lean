module
public import Proofs.normalized_log_height
public import Proofs.incomparable_valuation_subrings

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds Finset
open height_bounds_and_valuations_2
namespace height_bounds_and_valuations_2

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem basis_degree_bound {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : basis_structure 𝓑 P₀ y g H) : 𝓑.m + 1 ≤ g := by
  have h1 := hS.model.natDegree_eq
  have h2 : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω]
    simp
  have h3 := hS.degree.1
  omega

theorem height_nonneg_height_bounds_and_valuations_2 {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : basis_structure 𝓑 P₀ y g H) : 0 ≤ H :=
  (height_nonneg_height_reduction_main_theorem _).trans (hS.table 0 0 0 0)

theorem valuation_mul_height_bounds_and_valuations_2 (O : upper_range_set F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valuation_apply_x O (f * g) = valuation_apply_x O f * valuation_apply_x O g := by
  obtain ⟨φ, hφ, -⟩ := (localization_and_homogeneous_decomposition F K).1 O
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

theorem valuation_pow_height_bounds_and_valuations_2 (O : upper_range_set F K) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    valuation_apply_x O (f ^ n) = valuation_apply_x O f ^ n := by
  obtain ⟨φ, hφ, -⟩ := (localization_and_homogeneous_decomposition F K).1 O
  have h := map_pow φ ⟨f, hf⟩ n
  rw [hφ, hφ] at h
  exact h

theorem basis_element_height_bound_height_bounds_and_valuations_2 {𝓑 : witt_polynomial_data F K} {y : K} {H : ℝ} {O : upper_range_set F K}
    (hO : witt_vector_construction 𝓑 y H O) (a : 𝓑.witt_polynomial_data_index_type) : ht (valuation_apply_x O (𝓑.s a)) ≤ (a.2 + 1 : ℕ) * H := by
  obtain ⟨htm, h_log_height_bound_3⟩ := hO.2.2 𝓑.t (Or.inl rfl)
  obtain ⟨hdm, h_is_unit_diff⟩ := hO.2.2 (𝓑.dual a.1) (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))
  have pm_intertwining : 𝓑.t ^ (a.2 : ℕ) ∈ O.1 := pow_mem htm _
  unfold witt_polynomial_data.s
  rw [valuation_mul_height_bounds_and_valuations_2 O pm_intertwining hdm, valuation_pow_height_bounds_and_valuations_2 O htm]
  refine (ht_mul_le_valuation_height_bounds_5 _ _).trans ?_
  rw [ht_pow]
  push_cast
  nlinarith [height_nonneg_height_reduction_main_theorem (valuation_apply_x O 𝓑.t)]

theorem height_nat_coeq (e : ℕ) : ht (e : F) = Real.log e := by
  have h := ht_int_eq_log_max (F := F) (e : ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at h
  rw [h]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [max_eq_left (by exact_mod_cast he)]

theorem height_finset_sum_bound_height_bounds_and_valuations_2 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp only [div_mul_cancel₀ _ hd.ne']
  linarith

theorem table_entry_height_bound {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : basis_structure 𝓑 P₀ y g H) (l l' a : Fin (𝓑.m + 1)) (e : ℕ) :
    ht ((𝓑.table l l' a).eval (e : F)) ≤
      (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) := by
  set p := 𝓑.table l l' a with hp
  have total_coeff_degree : p.natDegree < 2 * g + 1 := by
    by_cases h0 : p = 0
    · rw [h0]; simp
    · have hle : p.natDegree + 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' := 𝓑.hermite_degree_bound l l' a h0
      have := hS.degree_index_bound l
      have := hS.degree_index_bound l'
      omega
  rw [eval_eq_sum_range' total_coeff_degree]
  refine (height_finset_sum_bound_height_bounds_and_valuations_2 _ _).trans ?_
  have log_height_bound_2 : ∀ i ∈ Finset.range (2 * g + 1),
      ht (p.coeff i * (e : F) ^ i) ≤ H + i * Real.log e := by
    intro i _
    refine (ht_mul_le_valuation_height_bounds_5 _ _).trans ?_
    rw [ht_pow, height_nat_coeq]
    have := hS.table l l' a i
    rw [← hp] at this
    linarith
  have hsum := Finset.sum_le_sum log_height_bound_2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul] at hsum
  have fiber_product_construction : (∑ i ∈ Finset.range (2 * g + 1), (i : ℝ)) = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    have h' : (∑ i ∈ Finset.range (2 * g + 1), i) = g * (2 * g + 1) := by
      have : (2 * g + 1 - 1) = 2 * g := by omega
      rw [this] at h
      nlinarith
    have h'' := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at h''
    exact h''
  rw [fiber_product_construction, nsmul_eq_mul] at hsum
  simp only [Finset.card_range]
  push_cast at hsum ⊢
  linarith

theorem basis_empty_when_degree_one {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {H : ℝ}
    (hS : basis_structure 𝓑 P₀ y 1 H) : Fintype.card 𝓑.witt_polynomial_data_index_type = 0 := by
  have hm : 𝓑.m = 0 := by have := basis_degree_bound hS; omega
  rw [Fintype.card_sigma]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : l = 0 := Fin.ext (by have := l.isLt; simp; omega)
  subst hl
  simp [𝓑.d_zero]

theorem transition_matrix_height_bound {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} (hS : basis_structure 𝓑 P₀ y g H) (hq : ∀ j, witt_vector_construction 𝓑 y H (q j))
    (a j : 𝓑.witt_polynomial_data_index_type) : ht (inverse_basis_transition_matrix 𝓑 q a j) ≤ 2 * (g ^ 3 * H + g * Real.log (g + 1)) := by
  have hH := height_nonneg_height_bounds_and_valuations_2 hS
  have hn : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have hnr : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) ≤ g := by exact_mod_cast hn
  unfold inverse_basis_transition_matrix
  refine (matrix_inverse_entry_height_bound _ a j).trans ?_
  have h_p_divides : ∀ i b : 𝓑.witt_polynomial_data_index_type,
      ht ((Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b)) i b) ≤ g * H := by
    intro i b
    simp only [Matrix.of_apply]
    refine (basis_element_height_bound_height_bounds_and_valuations_2 (hq i) b).trans ?_
    have hb : (b.2 : ℕ) + 1 ≤ g := by
      have := b.2.isLt
      have := hS.degree_index_bound b.1
      omega
    have hb' : (((b.2 : ℕ) + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hb' hH
  have hsum : ∑ i : 𝓑.witt_polynomial_data_index_type, ∑ b : 𝓑.witt_polynomial_data_index_type,
      ht ((Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b)) i b) ≤
        (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * ((Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * (g * H)) := by
    calc _ ≤ ∑ i : 𝓑.witt_polynomial_data_index_type, ∑ b : 𝓑.witt_polynomial_data_index_type, (g : ℝ) * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => h_p_divides i b
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have g_le_poly_bound : (0 : ℝ) ≤ g * H := mul_nonneg (Nat.cast_nonneg _) hH
  have h1 : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * ((Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * (g * H)) ≤ g ^ 3 * H := by
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝓑.witt_polynomial_data_index_type := Nat.cast_nonneg _
    calc _ ≤ (g : ℝ) * ((g : ℝ) * (g * H)) := by gcongr
      _ = _ := by ring
  have nonvanishing_log_representation : Real.log ((Fintype.card 𝓑.witt_polynomial_data_index_type + 1 : ℕ) : ℝ) ≤ Real.log (g + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have h_log_nonneg_8 : 0 ≤ Real.log ((Fintype.card 𝓑.witt_polynomial_data_index_type + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card 𝓑.witt_polynomial_data_index_type) : (0 : ℝ) ≤ _)])
  have h2 : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * Real.log ((Fintype.card 𝓑.witt_polynomial_data_index_type + 1 : ℕ) : ℝ) ≤
      g * Real.log (g + 1) := by
    gcongr
  linarith

def lift_growth_bound_holds (g : ℕ) (H : ℝ) : ℝ :=
  (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) * H + (2 * g ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2)

theorem valuation_mul_repeat (O : upper_range_set F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valuation_apply_x O (f * g) = valuation_apply_x O f * valuation_apply_x O g := by
  obtain ⟨φ, hφ, -, -⟩ := (localization_and_homogeneous_decomposition F K).1 O
  have h1 := hφ ⟨f * g, mul_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f * g, mul_mem hf hg⟩ = φ ⟨f, hf⟩ * φ ⟨g, hg⟩ := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem valuation_add_height_bounds_and_valuations_2 (O : upper_range_set F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valuation_apply_x O (f + g) = valuation_apply_x O f + valuation_apply_x O g := by
  obtain ⟨φ, hφ, -, -⟩ := (localization_and_homogeneous_decomposition F K).1 O
  have h1 := hφ ⟨f + g, add_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f + g, add_mem hf hg⟩ = φ ⟨f, hf⟩ + φ ⟨g, hg⟩ := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem valuation_sub_height_bounds_and_valuations_2 (O : upper_range_set F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valuation_apply_x O (f - g) = valuation_apply_x O f - valuation_apply_x O g := by
  obtain ⟨φ, hφ, -, -⟩ := (localization_and_homogeneous_decomposition F K).1 O
  have h1 := hφ ⟨f - g, sub_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f - g, sub_mem hf hg⟩ = φ ⟨f, hf⟩ - φ ⟨g, hg⟩ := map_sub φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem valuation_algebra_map_height_bounds_and_valuations_2 (O : upper_range_set F K) (c : F) : valuation_apply_x O (algebraMap F K c) = c :=
  ((localization_and_homogeneous_decomposition F K).1 O).choose_spec.2.1 c

theorem valuation_finset_sum_height_bounds_and_valuations_2 (O : upper_range_set F K) {ι : Type} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ O.1) : valuation_apply_x O (∑ i ∈ s, x i) = ∑ i ∈ s, valuation_apply_x O (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_algebra_map_height_bounds_and_valuations_2 O 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ O.1 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      valuation_add_height_bounds_and_valuations_2 O (hx i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem height_of_product_le_sum_of_heights_height_bounds_and_valuations_2 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_prod_le s x
  simp only [ht]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem height_bound_for_specialized_coefficient {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} (hS : basis_structure 𝓑 P₀ y g H) (hq : ∀ j, witt_vector_construction 𝓑 y H (q j))
    (hN : separating_valuations_heights_valuations_kahler 𝓑 q) {c : F} (hc : critical_value_set 𝓑 q c) : ht c ≤ lift_growth_bound_holds g H := by
  have hm := basis_degree_bound hS
  have hH := height_nonneg_height_bounds_and_valuations_2 hS
  have hg1 : 1 ≤ g := by omega
  have h_g_le_n_3 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have h_abs_m_eq : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
  have hn : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  set L := Real.log (2 * g + 2) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg (by linarith)
  have nonvanishing_log_representation : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * g + 2 → Real.log x ≤ L := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hx0
    · simpa using l_pos
    · exact Real.log_le_log hx0 hx
  have h_log_bound_4 : ∀ e : ℕ, e ≤ g → Real.log e ≤ L := fun e he =>
    nonvanishing_log_representation e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he
                                                              linarith)
  have h_log_two_nonneg : Real.log 2 ≤ L := nonvanishing_log_representation 2 (by norm_num) (by linarith)
  have logHeight_nat_bound : ∀ e : ℕ, e ≤ g → ht ((e : ℕ) : F) ≤ L := by
    intro e he
    have h := ht_int_eq_log_max (F := F) (e : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]
    apply nonvanishing_log_representation _ (le_trans zero_le_one (le_max_right _ _))
    have : (e : ℝ) ≤ g := by exact_mod_cast he
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  have helper_prop_in_P : ∀ j, ht (valuation_apply_x (q j) 𝓑.t) ≤ H := fun j => ((hq j).2.2 𝓑.t (Or.inl rfl)).2
  have hdiff : ∀ (j : 𝓑.witt_polynomial_data_index_type) (e : ℕ), e ≤ g → ht ((e : F) - valuation_apply_x (q j) 𝓑.t) ≤ 2 * L + H := by
    intro j e he
    have h1 := ht_sub_le ((e : F)) (valuation_apply_x (q j) 𝓑.t)
    have h3 := logHeight_nat_bound e he
    have h2 := helper_prop_in_P j
    linarith
  have hfin : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α ≤ 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 →
      β ≤ 2 * g ^ 3 + g ^ 2 + 2 * g + 3 → α * H + β * L ≤ lift_growth_bound_holds g H := by
    intro α β _ _ hα hβ
    unfold lift_growth_bound_holds
    exact add_le_add (mul_le_mul_of_nonneg_right hα hH) (mul_le_mul_of_nonneg_right hβ l_pos)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := by positivity
  have hg3 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ h_g_le_n_3
  rcases hc with ⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, (⟨j, rfl⟩ | rfl | rfl)⟩
  · rcases hf with rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩
    · refine (helper_prop_in_P j).trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.ω l) (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine (basis_element_height_bound_height_bounds_and_valuations_2 (hq j) a).trans ?_
      have ha : a.2.1 + 1 ≤ g := by
        have h1 := a.2.isLt
        have h2 := hS.degree_index_bound a.1
        omega
      have h_ceil_bound_2 : ((a.2.1 + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast ha
      have := hfin ((a.2.1 + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl (by nlinarith) (by nlinarith)
      linarith
    · have coroot_commutes_with_other_e : e ≤ g := he.trans hn
      by_cases hmem : dual_basis_coefficient 𝓑 e a b ∈ (q j).1
      · have t_in_o : 𝓑.t ∈ (q j).1 := ((hq j).2.2 _ (Or.inl rfl)).1
        have h_dual_in_q : ∀ l, 𝓑.dual l ∈ (q j).1 := fun l =>
          ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
        have h_alg_map_mem_2 : ∀ c : F, algebraMap F K c ∈ (q j).1 := (q j).2.1
        have h_u_good : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem (h_alg_map_mem_2 _) t_in_o
        have hvu : valuation_apply_x (q j) (algebraMap F K (e : F) - 𝓑.t) = (e : F) - valuation_apply_x (q j) 𝓑.t := by
          rw [valuation_sub_height_bounds_and_valuations_2 _ (h_alg_map_mem_2 _) t_in_o, valuation_algebra_map_height_bounds_and_valuations_2]
        have h_v_eq_one : valuation_apply_x (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
          rw [hvu, sub_ne_zero]
          exact (hN.2.1 j e he).symm
        have hu0 : algebraMap F K (e : F) - 𝓑.t ≠ 0 := by
          intro h
          apply h_v_eq_one
          rw [h]
          simpa using valuation_algebra_map_height_bounds_and_valuations_2 (q j) 0
        have hnum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            dual_basis_coefficient 𝓑 e a b * (algebraMap F K (e : F) - 𝓑.t) := by
          unfold dual_basis_coefficient
          rw [div_mul_cancel₀ _ hu0]
        have tensor_eval_eq : valuation_apply_x (q j) (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            ∑ l, valuation_apply_x (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F) := by
          rw [valuation_finset_sum_height_bounds_and_valuations_2 _ _ _ (fun l _ => mul_mem (h_dual_in_q l) (h_alg_map_mem_2 _))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [valuation_mul_repeat _ (h_dual_in_q l) (h_alg_map_mem_2 _), valuation_algebra_map_height_bounds_and_valuations_2]
        have complex_sign_to_zmod2 : valuation_apply_x (q j) (dual_basis_coefficient 𝓑 e a b) =
            (∑ l, valuation_apply_x (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) /
              ((e : F) - valuation_apply_x (q j) 𝓑.t) := by
          rw [← hvu, eq_div_iff h_v_eq_one, ← valuation_mul_repeat _ hmem h_u_good, ← hnum, tensor_eval_eq]
        rw [complex_sign_to_zmod2]
        refine (ht_div_le _ _).trans ?_
        have hsum := height_finset_sum_bound_height_bounds_and_valuations_2 (Finset.univ : Finset (Fin (𝓑.m + 1)))
          (fun l => valuation_apply_x (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F))
        have log_height_bound_2 : ∀ l : Fin (𝓑.m + 1), ht (valuation_apply_x (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by
          intro l
          refine (ht_mul_le_valuation_height_bounds_5 _ _).trans ?_
          have h1 := ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2
          have h2 := table_entry_height_bound hS l b a e
          have h3 := h_log_bound_4 e coroot_commutes_with_other_e
          have h4 : Real.log (2 * g + 1) ≤ L := nonvanishing_log_representation _ (by positivity) (by linarith)
          have h5 : g * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
            apply mul_le_mul_of_nonneg_left h3; positivity
          linarith
        have h_sum_eq_2 : ∑ l : Fin (𝓑.m + 1), ht (valuation_apply_x (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            (𝓑.m + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) := by
          refine (Finset.sum_le_sum fun l _ => log_height_bound_2 l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
        have hcard : Real.log ((Finset.univ : Finset (Fin (𝓑.m + 1))).card) ≤ L := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact nonvanishing_log_representation _ (by positivity) (by push_cast; linarith)
        have hd := hdiff j e coroot_commutes_with_other_e
        have hinner : 0 ≤ H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by positivity
        have hmul : ((𝓑.m : ℝ) + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) ≤
            g * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) :=
          mul_le_mul_of_nonneg_right h_abs_m_eq hinner
        have := hfin (2 * g ^ 2 + 2 * g + 1) (2 * g ^ 3 + g ^ 2 + g + 3) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith)
        nlinarith
      · have h0 : valuation_apply_x (q j) (dual_basis_coefficient 𝓑 e a b) = 0 := by
          simp [valuation_apply_x, hmem]
        rw [h0, ht_zero_valuation_height_bounds_5]
        have := hfin 0 0 le_rfl le_rfl (by nlinarith) (by nlinarith)
        linarith
  · refine (transition_matrix_height_bound hS hq a j).trans ?_
    have h1 : Real.log (g + 1) ≤ L := nonvanishing_log_representation _ (by positivity) (by linarith)
    have h2 : (g : ℝ) * Real.log (g + 1) ≤ g * L := mul_le_mul_of_nonneg_left h1 (by positivity)
    have := hfin (2 * g ^ 3) (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [ht_inv_valuation_height_bounds_5]
    refine (hdiff j e (he.trans hn)).trans ?_
    have := hfin 1 2 zero_le_one zero_le_two (by nlinarith) (by nlinarith)
    linarith
  · refine (height_of_product_le_sum_of_heights_height_bounds_and_valuations_2 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [ht_inv_valuation_height_bounds_5]
    refine (height_of_product_le_sum_of_heights_height_bounds_and_valuations_2 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

end Values

end height_bounds_and_valuations_2
end valuation_height_bounds_4.heights_valuations_kahler
