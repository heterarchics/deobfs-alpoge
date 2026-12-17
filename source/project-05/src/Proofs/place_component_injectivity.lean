module
public import Proofs.finite_place_det_bounds
public import Proofs.minkowski_lattice_bound
public import Proofs.gram_matrix_height
public import Proofs.schwarz_lemma_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def index_to_infinite_place : index K → InfinitePlace K
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

private def index_to_real_linear_map : index K → ℂ →ₗ[ℝ] ℝ
  | Sum.inl _ => Complex.reLm
  | Sum.inr w => if w.2 = 0 then Complex.reLm else Complex.imLm

private def place_component_linear_map (w : InfinitePlace K) (k : Fin n) : (index K × Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj (Sum.inl ⟨w, hw⟩, k)
  else
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k) +
      LinearMap.mulRight ℝ Complex.I ∘ₗ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)

private theorem place_component_eval (w : InfinitePlace K) (k : Fin n) (z : Fin n → K) :
    place_component_linear_map w k (mixed_embedding_additive_map K n z) = w.embedding (z k) := by
  unfold place_component_linear_map
  split_ifs with hw
  · simp [mixed_embedding_additive_map_apply, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, mixed_embedding_additive_map_apply,
      stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex,
      LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    exact Complex.re_add_im _

private def matrix_to_real_linear_map (A : zeta_function_structure K n) : (index K × Fin n → ℝ) →ₗ[ℝ] (index K × Fin n → ℝ) :=
  LinearMap.pi fun p => index_to_real_linear_map p.1 ∘ₗ ∑ k,
    LinearMap.mulLeft ℝ ((index_to_infinite_place p.1).embedding (A.inf (index_to_infinite_place p.1) p.2 k)) ∘ₗ
      place_component_linear_map (index_to_infinite_place p.1) k

private theorem matrix_linear_map_pointwise (A : zeta_function_structure K n) (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    matrix_to_real_linear_map A y p = index_to_real_linear_map p.1 (∑ k, (index_to_infinite_place p.1).embedding (A.inf (index_to_infinite_place p.1) p.2 k) *
      place_component_linear_map (index_to_infinite_place p.1) k y) := by
  simp [matrix_to_real_linear_map, LinearMap.sum_apply]

private theorem matrix_linear_map_on_embedding_vector (A : zeta_function_structure K n) (z : Fin n → K) (p : index K × Fin n) :
    matrix_to_real_linear_map A (mixed_embedding_additive_map K n z) p =
      index_to_real_linear_map p.1 ((index_to_infinite_place p.1).embedding ((A.inf (index_to_infinite_place p.1) *ᵥ z) p.2)) := by
  rw [matrix_linear_map_pointwise]
  congr 1
  simp only [place_component_eval, Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem matrix_linear_map_injective (A : zeta_function_structure K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    Function.Injective (matrix_to_real_linear_map A) := by
  refine (injective_iff_map_eq_zero (matrix_to_real_linear_map A)).2 fun y hy => ?_
  have hζ : ∀ w : InfinitePlace K, ∀ k, place_component_linear_map w k y = 0 := by
    intro w
    set c : Matrix (Fin n) (Fin n) ℂ := (A.inf w).map w.embedding with hc
    have hc_left : c.det ≠ 0 := by
      rw [hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (hA w)
    have hcz : c *ᵥ (fun k => place_component_linear_map w k y) = 0 := by
      funext j
      by_cases hw : w.IsReal
      · have h1 := congrFun hy (Sum.inl ⟨w, hw⟩, j)
        rw [matrix_linear_map_pointwise] at h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, index_to_infinite_place, index_to_real_linear_map] using h1
        · simp only [c, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
            Pi.zero_apply, Complex.zero_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [place_component_linear_map, dif_pos hw]
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
            Complex.ofRealCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, add_zero]
          rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, zero_mul]
      · have hc' := not_isReal_iff_isComplex.1 hw
        have h0 := congrFun hy (Sum.inr (⟨w, hc'⟩, 0), j)
        have h1 := congrFun hy (Sum.inr (⟨w, hc'⟩, 1), j)
        rw [matrix_linear_map_pointwise] at h0 h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, index_to_infinite_place, index_to_real_linear_map] using h0
        · simpa [c, Matrix.mulVec, dotProduct, index_to_infinite_place, index_to_real_linear_map] using h1
    have h := Matrix.eq_zero_of_mulVec_eq_zero hc_left hcz
    exact fun k => congrFun h k
  funext ⟨τ, k⟩
  rcases τ with w | ⟨w, i⟩
  · have h := hζ w.1 k
    rw [place_component_linear_map, dif_pos w.2] at h
    simpa using h
  · have h := hζ w.1 k
    rw [place_component_linear_map, dif_neg (not_isReal_iff_isComplex.2 w.2)] at h
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
    simp at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    fin_cases i <;> simp_all

private theorem matrix_entry_bound_height_and_lattice_definitions (A : zeta_function_structure K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (p q : index K × Fin n) :
    |LinearMap.toMatrix' (matrix_to_real_linear_map A) p q| ≤ 2 * n * Real.exp h₁ := by
  rw [LinearMap.toMatrix'_apply, matrix_linear_map_pointwise]
  set e : index K × Fin n → ℝ := Pi.single q 1 with he
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ (τ : index K) (c : ℂ), |index_to_real_linear_map τ c| ≤ ‖c‖ := by
    intro τ c
    rcases τ with w | ⟨w, i⟩
    · exact Complex.abs_re_le_norm c
    · simp only [index_to_real_linear_map]
      split_ifs
      · exact Complex.abs_re_le_norm c
      · exact Complex.abs_im_le_norm c
  have hy : ∀ r, |e r| ≤ 1 := by
    intro r
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hζ : ∀ (w : InfinitePlace K) (k : Fin n), ‖place_component_linear_map w k e‖ ≤ 2 := by
    intro w k
    unfold place_component_linear_map
    split_ifs with hw
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
      linarith [hy (Sum.inl ⟨w, hw⟩, k)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k),
        hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)]
  refine (valuation_bound_estimate_discriminant_solution_decomposition _ _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖(index_to_infinite_place p.1).embedding (A.inf (index_to_infinite_place p.1) p.2 k) * place_component_linear_map (index_to_infinite_place p.1) k e‖
      ≤ ∑ _k : Fin n, Real.exp h₁ * 2 := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_embedding_le_house _ _).trans (hh _ _ _)) (hζ _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * n * Real.exp h₁ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem matrix_linear_map_det_nonzero (A : zeta_function_structure K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    (LinearMap.toMatrix' (matrix_to_real_linear_map A)).det ≠ 0 := by
  have hinj : Function.Injective (LinearMap.toMatrix' (matrix_to_real_linear_map A)).mulVec := by
    intro y y' h
    apply matrix_linear_map_injective A hA
    simpa [LinearMap.toMatrix'_mulVec] using h
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private theorem det_bound_house_bound (A : zeta_function_structure K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) :
    |(LinearMap.toMatrix' (matrix_to_real_linear_map A)).det| ≤
      (Fintype.card (index K × Fin n)).factorial *
        (2 * n * Real.exp h₁) ^ Fintype.card (index K × Fin n) := by
  have h := det_le (A := LinearMap.toMatrix' (matrix_to_real_linear_map A)) (abv := AbsoluteValue.abs)
    (fun p q => matrix_entry_bound_height_and_lattice_definitions A hh p q)
  simpa [nsmul_eq_mul] using h

private theorem sum_index_eq_sum_infinite_places (f : InfinitePlace K → ℝ) :
    ∑ τ : index K, f (index_to_infinite_place τ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w => (w.mult : ℝ) * f w)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, index_to_infinite_place, mult_isReal,
    mult_isComplex, two_mul]

private theorem card_index_eq_finrank : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
    NumberField.mixedEmbedding.finrank (K := K)]

private def scaled_inf_matrix (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Real.exp (-b w i) : ℂ) * w.embedding (A.inf w i j)

private theorem scaled_matrix_vec_norm (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (j : Fin n) :
    ‖(scaled_inf_matrix A b w *ᵥ fun l => w.embedding (z l)) j‖ =
      Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) := by
  have h : (scaled_inf_matrix A b w *ᵥ fun l => w.embedding (z l)) j =
      (Real.exp (-b w j) : ℂ) * w.embedding ((A.inf w *ᵥ z) j) := by
    simp only [scaled_inf_matrix, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    InfinitePlace.norm_embedding_eq]

private def choose_perm (hP : matrix_permutation_norm_bound_height_and_lattice_definitions_3) (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (w : InfinitePlace K) : Equiv.Perm (Fin n) :=
  Classical.choose (hP n (scaled_inf_matrix A b w) fun i j => w.embedding (x i j))

private theorem minkowski_contradiction (hP : matrix_permutation_norm_bound_height_and_lattice_definitions_3) (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : successive_minima_condition A a b x lam) (z : Fin n → K) (hz : z ∈ energy_vector A a) (norm_nonneg_z : z ≠ 0)
    (height_product_bound_height_invariance_and_dependence : ∀ w i, Real.exp (-b w (choose_perm hP A b x w i)) *
      w ((A.inf w *ᵥ z) (choose_perm hP A b x w i)) < lam i / (n * 2 ^ n)) : False := by
  obtain ⟨hli, hk⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact norm_nonneg_z (funext fun i => i.elim0)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bounded_function_finset : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbx : ⇑bounded_function_finset = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := bounded_function_finset.repr z with ht
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => norm_nonneg_z (by
    have := bounded_function_finset.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 height_of_finite_family_nonneg
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have h_t_zero_beyond_m : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have threshold_le_u : ∀ (y : Fin n → K) (k : ℕ),
      y ∈ bool_injection x k ↔ ↑(bounded_function_finset.repr y).support ⊆ {j : Fin n | j.val < k} := by
    intro y k
    rw [bool_injection, ← hbx, Module.Basis.mem_span_image]
  have z_not_in_span : z ∉ bool_injection x m.val := by
    rw [threshold_le_u]
    intro h
    have h' : m.val < m.val := h (Finsupp.mem_support_iff.2 htm)
    exact lt_irrefl _ h'
  have hmono : ∀ i j : Fin n, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    have hxj : x j ∉ bool_injection x i.val := by
      rw [threshold_le_u, ← hbx, bounded_function_finset.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero]
      simpa using not_lt.2 hij
    calc lam i ≤ archimedean_height A b (x j) := (hk i).2.2 (x j) (hk j).1 hxj
      _ = lam j := ((hk j).2.1).symm
  have h_lam_nonneg : 0 ≤ lam m := by rw [(hk m).2.1]; exact minkowski_lattice_function_nonneg _ _ _
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have h_eval_vanishes : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (bounded_function_finset.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have cubic_diophantine_bound_for_helper_fn : ∀ w j, Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < lam m := by
    intro w j
    set π := choose_perm hP A b x w with hπ
    have hspec := Classical.choose_spec (hP n (scaled_inf_matrix A b w) fun i j => w.embedding (x i j))
    set U := scaled_inf_matrix A b w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_eval_vanishes, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [h_t_zero_beyond_m i (Fin.lt_iff_val_lt_val.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, scaled_matrix_vec_norm]
      calc _ < lam i / (n * 2 ^ n) := height_product_bound_height_invariance_and_dependence w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono i m hi) hc.le
    have h_intro_9 : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by rw [if_pos (by omega)]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have h_root_2 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left h_intro_9 (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push_neg at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self h_lam_nonneg hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, scaled_matrix_vec_norm] at h
  have number_field_height_bound_main : archimedean_height A b z < lam m := by
    unfold archimedean_height
    obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace K =>
      ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    rw [← hw₀]
    obtain ⟨j₀, sieve_bound⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Real.exp (-b w₀ i) * w₀ ((A.inf w₀ *ᵥ z) i))
    rw [← sieve_bound]
    exact cubic_diophantine_bound_for_helper_fn w₀ j₀
  exact absurd ((hk m).2.2 z hz z_not_in_span) (not_le.2 number_field_height_bound_main)

private def diagonal_scaled_matrix (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) :
    Matrix (index K × Fin n) (index K × Fin n) ℝ :=
  diagonal (fun p => Real.exp (-b (index_to_infinite_place p.1) p.2)) * LinearMap.toMatrix' (matrix_to_real_linear_map A)

private theorem diagonal_scaled_matrix_vec (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ)
    (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    (diagonal_scaled_matrix A b *ᵥ y) p = Real.exp (-b (index_to_infinite_place p.1) p.2) * matrix_to_real_linear_map A y p := by
  rw [diagonal_scaled_matrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, LinearMap.toMatrix'_mulVec]

private theorem det_diagonal_scaled_matrix (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) :
    |(diagonal_scaled_matrix A b).det| = Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
      |(LinearMap.toMatrix' (matrix_to_real_linear_map A)).det| := by
  rw [diagonal_scaled_matrix, det_mul, det_diagonal, abs_mul, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Fintype.sum_prod_type]
  congr 2
  rw [← sum_index_eq_sum_infinite_places (fun w => ∑ j, b w j)]
  simp only [sum_neg_distrib]

private theorem place_wise_bound (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (ρ : index K × Fin n → ℝ) (height_product_bound_height_invariance_and_dependence : ∀ p, |(diagonal_scaled_matrix A b *ᵥ mixed_embedding_additive_map K n z) p| < ρ p)
    (w : InfinitePlace K) (j : Fin n) (c : ℝ) (hc : ∀ τ, index_to_infinite_place τ = w → ρ (τ, j) ≤ c) :
    Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < 2 * c := by
  set s := w.embedding ((A.inf w *ᵥ z) j) with hs
  have hwn : w ((A.inf w *ᵥ z) j) = ‖s‖ := (InfinitePlace.norm_embedding_eq w _).symm
  have he := Real.exp_pos (-b w j)
  rw [hwn]
  by_cases hw : w.IsReal
  · have h := height_product_bound_height_invariance_and_dependence (Sum.inl ⟨w, hw⟩, j)
    rw [diagonal_scaled_matrix_vec, matrix_linear_map_on_embedding_vector] at h
    have hsre : ‖s‖ = |s.re| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs,
        Complex.ofReal_re]
    have h_teichmuller_mem := hc (Sum.inl ⟨w, hw⟩) rfl
    simp only [index_to_infinite_place, index_to_real_linear_map, Complex.reLm_coe] at h
    rw [abs_mul, abs_of_pos he, ← hs] at h
    rw [hsre]
    have h0 : 0 ≤ Real.exp (-b w j) * |s.re| := mul_nonneg he.le (abs_nonneg _)
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := height_product_bound_height_invariance_and_dependence (Sum.inr (⟨w, hcx⟩, 0), j)
    have h1 := height_product_bound_height_invariance_and_dependence (Sum.inr (⟨w, hcx⟩, 1), j)
    rw [diagonal_scaled_matrix_vec, matrix_linear_map_on_embedding_vector] at h0 h1
    simp only [index_to_infinite_place, index_to_real_linear_map, Complex.reLm_coe, Complex.imLm_coe] at h0 h1
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Complex.reLm_coe,
      Complex.imLm_coe] at h0 h1
    rw [abs_mul, abs_of_pos he, ← hs] at h0 h1
    have h_delta_bound_4 := hc (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have rho_cont_diff := hc (Sum.inr (⟨w, hcx⟩, 1)) rfl
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have := mul_le_mul_of_nonneg_left hn he.le
    linarith

theorem lam_positive_height_and_lattice_definitions (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : successive_minima_condition A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0) (i : Fin n) : 0 < lam i := by
  obtain ⟨hli, hk⟩ := hS
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hx0 : x i ≠ 0 := hli.ne_zero i
  have h_eval_eq_zero : A.inf w *ᵥ x i ≠ 0 := fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero (hA w) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h_eval_eq_zero
  have hpos : 0 < w ((A.inf w *ᵥ x i) j) := InfinitePlace.pos_iff.2 (by simpa using hj)
  rw [(hk i).2.1]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (place_bound_componentwise A b (x i) w j)

theorem minkowski_main_bound (hP : matrix_permutation_norm_bound_height_and_lattice_definitions_3) (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : successive_minima_condition A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0)
    (hT : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (hn : 0 < n) :
    (∏ i, lam i / (2 * n * 2 ^ n)) ^ Module.finrank ℚ K ≤
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
        (((Module.finrank ℚ K * n).factorial : ℝ) *
          (2 * n * Real.exp h₁) ^ (Module.finrank ℚ K * n)) *
        ((∏ v ∈ A.T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n) := by
  obtain ⟨L, hd, hz, hl_in_orthocomp, covolume_bound_snd⟩ := zlattice_covolume_bound A a hT
  have is_homogeneous_2 := lam_positive_height_and_lattice_definitions A a b x lam hS hA
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set π := choose_perm hP A b x with hπ
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have h_c0_pos : 0 < c0 := by positivity
  set ρ : index K × Fin n → ℝ := fun p => lam ((π (index_to_infinite_place p.1)).symm p.2) / c0 with hρ
  have rho_pos : ∀ p, 0 < ρ p := fun p => div_pos (is_homogeneous_2 _) h_c0_pos
  have hG : (diagonal_scaled_matrix A b).det ≠ 0 := by
    rw [diagonal_scaled_matrix, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (Real.exp_pos _).ne')
      (matrix_linear_map_det_nonzero A hA)
  have log_bound_2 := minkowski_type_lattice_bound_height_and_lattice_definitions_2 L (diagonal_scaled_matrix A b) hG ρ rho_pos (fun y hy height_product_bound_height_invariance_and_dependence => by
    obtain ⟨z, z_exists, rfl⟩ := hl_in_orthocomp y hy
    by_contra hy0
    have norm_nonneg_z : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    refine minkowski_contradiction hP A a b x lam hS z z_exists norm_nonneg_z fun w i => ?_
    have h := place_wise_bound A b z ρ height_product_bound_height_invariance_and_dependence w (π w i) (lam i / c0) (fun τ hτ => by
      simp only [hρ, hτ, Equiv.symm_apply_apply, le_refl])
    calc _ < 2 * (lam i / c0) := h
      _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp)
  have hL : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ K := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ τ : index K, ∏ j, ρ (τ, j) = ∏ i, lam i / c0 := fun τ =>
      Equiv.prod_comp (π (index_to_infinite_place τ)).symm (fun i => lam i / c0)
    rw [prod_congr rfl fun τ _ => h1 τ, prod_const, card_univ, card_index_eq_finrank]
  have det_bound_divisibility := det_bound_house_bound A hh
  rw [Fintype.card_prod, card_index_eq_finrank, Fintype.card_fin] at det_bound_divisibility
  rw [hL, det_diagonal_scaled_matrix] at log_bound_2
  refine log_bound_2.trans (mul_le_mul (mul_le_mul_of_nonneg_left det_bound_divisibility (Real.exp_pos _).le) covolume_bound_snd
    (ZLattice.covolume_pos L _).le (by positivity))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
