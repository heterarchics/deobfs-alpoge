module
public import Proofs.integral_lift_descent_bounds
public import Proofs.resultant_degree_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace height_growth_bounds_2
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

private lemma grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private lemma growing_func_dominates_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : id ≤ G := fun x =>
  (show x ≤ (x + 2) ^ 2 by nlinarith).trans (grow_fun_quadratic_lower_bound hG x)

private lemma iterate_99_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) :
    ∀ k b : ℕ, 1 ≤ k → (b + 2) ^ (2 ^ k) ≤ G^[k] b := by
  intro k b hk
  induction k, hk using Nat.le_induction with
  | base => simpa using grow_fun_quadratic_lower_bound hG b
  | succ k hk ih =>
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    calc ((b + 2) ^ 2 ^ k) ^ 2 ≤ (G^[k] b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ G (G^[k] b) := grow_fun_quadratic_lower_bound hG _

lemma lift_bound_on_g_prime {G G' : ℕ → ℕ} (hL : Lift G G') (g N : ℕ)
    (hN : N ≤ (g_cubed_times_twelve g + 1) ^ 2) :
    N * N ^ N * (N * (2 * g_cubed_times_twelve g * (g ^ 2 * g_cubed_times_twelve g + 2 * g + 1)) + 1) ≤ G' g := by
  obtain ⟨hG, hL⟩ := hL
  have hmono := Function.monotone_iterate_of_id_le (growing_func_dominates_id hG)
  have hle : ∀ x, x ≤ G x := fun x => growing_func_dominates_id hG x
  set u := g + 2 with hu
  have hu2 : 2 ≤ u := by omega
  have hgu : g ≤ u := by omega
  have hu1 : 1 ≤ u := by omega
  have hpos : ∀ m, 1 ≤ u ^ m := fun m => Nat.one_le_pow _ _ (by omega)
  have h12 : 12 ≤ u ^ 4 :=
    calc 12 ≤ 2 ^ 4 := by norm_num
      _ ≤ u ^ 4 := Nat.pow_le_pow_left hu2 4
  have h4 : 4 ≤ u ^ 2 :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ u ^ 2 := Nat.pow_le_pow_left hu2 2
  have hn : g_cubed_times_twelve g ≤ u ^ 7 := by
    unfold g_cubed_times_twelve
    calc 12 * g ^ 3 ≤ u ^ 4 * u ^ 3 := Nat.mul_le_mul h12 (Nat.pow_le_pow_left hgu 3)
      _ = u ^ 7 := by ring
  set n := g_cubed_times_twelve g
  have hN' : N ≤ u ^ 16 :=
    calc N ≤ (n + 1) ^ 2 := hN
      _ ≤ (u ^ 7 + u ^ 7) ^ 2 := by gcongr; exact hpos 7
      _ = 4 * u ^ 14 := by ring
      _ ≤ u ^ 2 * u ^ 14 := Nat.mul_le_mul_right _ h4
      _ = u ^ 16 := by ring
  have hP : 2 * n * (g ^ 2 * n + 2 * g + 1) ≤ u ^ 19 :=
    calc 2 * n * (g ^ 2 * n + 2 * g + 1) ≤ 2 * u ^ 7 * (u ^ 2 * u ^ 7 + 2 * u ^ 9 + u ^ 9) := by
          gcongr
          · calc g ≤ u := hgu
              _ = u ^ 1 := (pow_one u).symm
              _ ≤ u ^ 9 := Nat.pow_le_pow_right hu1 (by norm_num)
          · exact hpos 9
      _ = 4 * (2 * u ^ 16) := by ring
      _ ≤ u ^ 2 * (u * u ^ 16) := by gcongr
      _ = u ^ 19 := by ring
  have scalar_point_eq_zero : N * (2 * n * (g ^ 2 * n + 2 * g + 1)) + 1 ≤ u ^ 64 :=
    calc N * (2 * n * (g ^ 2 * n + 2 * g + 1)) + 1 ≤ u ^ 16 * u ^ 19 + u ^ 35 := by
          gcongr; exact hpos 35
      _ = 2 * u ^ 35 := by ring
      _ ≤ u * u ^ 35 := Nat.mul_le_mul_right _ hu2
      _ = u ^ 36 := by ring
      _ ≤ u ^ 64 := Nat.pow_le_pow_right hu1 (by norm_num)
  have hY : u ^ 64 ≤ G^[6] g := by
    simpa [hu] using iterate_99_bound hG 6 g (by norm_num)
  set Y := G^[6] g
  set Z := G^[7] g
  have map_eq_target : Y ≤ Z := hmono (by norm_num : 6 ≤ 7) g
  have h_card_bijection : N ≤ Y := hN'.trans ((Nat.pow_le_pow_right hu1 (by norm_num)).trans hY)
  have hNN : N ^ N ≤ Z :=
    calc N ^ N ≤ (Y + 2) ^ N := Nat.pow_le_pow_left (by omega) N
      _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G Y := hG.2 Y
      _ = Z := by simp only [Z, Y, Function.iterate_succ_apply']
  calc N * N ^ N * (N * (2 * n * (g ^ 2 * n + 2 * g + 1)) + 1) ≤ Z * Z * Z := by
        gcongr
        · exact h_card_bijection.trans map_eq_target
        · exact (scalar_point_eq_zero.trans hY).trans map_eq_target
    _ ≤ (Z + 2) ^ 3 := by nlinarith
    _ ≤ (Z + 2) ^ (Z + 2) := by
        have : 1 ≤ Z := (hpos 64).trans (hY.trans map_eq_target)
        exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G Z := hG.2 Z
    _ = G^[8] g := by simp only [Z, Function.iterate_succ_apply']
    _ ≤ G^[99] g := hmono (by norm_num : 8 ≤ 99) g
    _ ≤ G' g := hL g

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

lemma ht_nonneg_heights_valuations_kahler_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma finrank_q_F_positive : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma ht_mul_le_add_integral_point_heights (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma height_pow_homogeneous (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  unfold ht
  rw [Height.logHeight₁_pow, mul_div_assoc]

private lemma height_neg_eq_height_growth_bounds_4 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private lemma ht_prod_le_sum {α : Type} (s : Finset α) (x : α → F) :
    ht (∏ a ∈ s, x a) ≤ ∑ a ∈ s, ht (x a) := by
  unfold ht
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) (Nat.cast_nonneg _)

private lemma height_sum_bound_nat_index {α : Type} (s : Finset α) (x : α → F) :
    ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, ht (x a) := by
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_q_F_positive (F := F)
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma ht_natCast_le (e : ℕ) : ht (e : F) ≤ e := by
  have h := height_sum_bound_nat_index (Finset.range e) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
  rw [h1, mul_zero, add_zero] at h
  exact h.trans (Real.log_le_self (Nat.cast_nonneg _))

private lemma ht_matrix_det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) (h : ℝ)
    (h0 : 0 ≤ h)
    (hA : ∀ i j, ht (A i j) ≤ h) :
    ht A.det ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * (Fintype.card ι * h + 1) := by
  set N := Fintype.card ι
  have log_height_bound_2 : ∀ σ : Equiv.Perm ι, ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) ≤ N * h := by
    intro σ
    have hp : ht (∏ i, A (σ i) i) ≤ N * h := by
      refine (ht_prod_le_sum _ _).trans ?_
      calc ∑ i, ht (A (σ i) i) ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hA _ _
        _ = N * h := by simp [N]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]
      exact hp
    · rw [hs, Units.neg_smul, one_smul, height_neg_eq_height_growth_bounds_4]
      exact hp
  have h_log_factorial_bound : ((Fintype.card (Equiv.Perm ι) : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by
    rw [Fintype.card_perm]
    exact_mod_cast Nat.factorial_le_pow N
  rw [Matrix.det_apply]
  refine (height_sum_bound_nat_index _ _).trans ?_
  have hs : ∑ σ : Equiv.Perm ι, ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) * (N * h) := by
    calc _ ≤ ∑ _σ : Equiv.Perm ι, (N : ℝ) * h := Finset.sum_le_sum fun σ _ => log_height_bound_2 σ
      _ = _ := by simp
  have hl : Real.log (Finset.univ : Finset (Equiv.Perm ι)).card ≤ (N : ℝ) ^ N := by
    rw [Finset.card_univ]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans h_log_factorial_bound
  have h_nonneg_mul : 0 ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) h0
  nlinarith [mul_le_mul_of_nonneg_right h_log_factorial_bound h_nonneg_mul]

lemma ht_poly_eval_sum_bound (g n e : ℕ) (he : e ≤ n) (B : ℝ) (hB : 0 ≤ B) (q : F) (r : Fin g → F)
    (hq : ht q ≤ B) (hr : ∀ a, ht (r a) ≤ B) :
    ht (∑ a : Fin g, (e : F) ^ (a : ℕ) * (q * r a)) ≤ (g ^ 2 * n + 2 * g + 1 : ℕ) * (1 + B) := by
  have lift_zeros_mod_nilpotent : ht (e : F) ≤ n := (ht_natCast_le e).trans (by exact_mod_cast he)
  have log_height_bound_2 : ∀ a : Fin g, ht ((e : F) ^ (a : ℕ) * (q * r a)) ≤ g * n + 2 * B := by
    intro a
    refine (ht_mul_le_add_integral_point_heights _ _).trans ?_
    rw [height_pow_homogeneous]
    have h1 : (a : ℕ) * ht (e : F) ≤ g * n := by
      have ha : ((a : ℕ) : ℝ) ≤ g := by exact_mod_cast a.2.le
      exact mul_le_mul ha lift_zeros_mod_nilpotent (ht_nonneg_heights_valuations_kahler_3 _) (Nat.cast_nonneg _)
    linarith [ht_mul_le_add_integral_point_heights q (r a), hr a]
  refine (height_sum_bound_nat_index _ _).trans ?_
  have hs : ∑ a : Fin g, ht ((e : F) ^ (a : ℕ) * (q * r a)) ≤ g * (g * n + 2 * B) := by
    calc _ ≤ ∑ _a : Fin g, ((g : ℝ) * n + 2 * B) := Finset.sum_le_sum fun a _ => log_height_bound_2 a
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hl : Real.log (Finset.univ : Finset (Fin g)).card ≤ g := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Real.log_le_self (Nat.cast_nonneg _)
  push_cast
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (g : ℝ)) hn) hB, mul_nonneg hg hB]


omit [NumberField F] in
private lemma det_update_row_expand {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι F)
    (i₀ : ι) (u : ι → F) :
    (D.updateRow i₀ u).det = ∑ β, u β * (D.updateRow i₀ (Pi.single β 1)).det := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ i₀]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]

omit [NumberField F] in
private lemma kernel_vector_det_factorization {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin m) ι F) (v : ι → F) (cons_le_sum_pairs : v ≠ 0) (hAv : A.mulVec v = 0)
    (has_deriv_at_smul_single : ∀ w, A.mulVec w = 0 → ∃ a : F, w = a • v) :
    ∃ c : F, c ≠ 0 ∧ ∀ β, ∃ D : Matrix ι ι F,
      (∀ i j, D i j = 0 ∨ D i j = 1 ∨ ∃ l, D i j = A l j) ∧ c * v β = D.det := by
  classical
  obtain ⟨b, h_lin_indep_2, h_li, lin_indep_witness⟩ := exists_linearIndependent F (Set.range fun l => A l)
  have b_finite : b.Finite := (Set.finite_range _).subset h_lin_indep_2
  let _ : Fintype b := b_finite.fintype
  have existence_of_differentiable_determinant_function : LinearMap.ker A.mulVecLin = F ∙ v := by
    ext w
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hw
      obtain ⟨a, rfl⟩ := has_deriv_at_smul_single w hw
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [Matrix.mulVec_smul, hAv, smul_zero]
  have hrank : finrank F (Submodule.span F b) + 1 = Fintype.card ι := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [existence_of_differentiable_determinant_function, finrank_span_singleton cons_le_sum_pairs, Module.finrank_fintype_fun_eq_card] at h1
    have h2 : finrank F (LinearMap.range A.mulVecLin) = finrank F (Submodule.span F b) := by
      rw [h_li]
      exact A.rank_eq_finrank_span_row
    rw [← h2]
    exact h1
  have hcard : Fintype.card b + 1 = Fintype.card ι := by
    rw [← hrank, finrank_span_set_eq_card (s := b) lin_indep_witness, Set.toFinset_card]
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp cons_le_sum_pairs
  have hsub : Fintype.card {i // i ≠ i₀} = Fintype.card b := by
    have := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
    rw [Fintype.card_option] at this
    omega
  let e : {i // i ≠ i₀} ≃ b := Fintype.equivOfCardEq hsub
  let R : (ι → F) → Matrix ι ι F := fun u => Matrix.of fun i =>
    Option.elim ((Equiv.optionSubtypeNe i₀).symm i) u fun k => (e k : ι → F)
  have r_nonneg : ∀ u, R u i₀ = u := fun u => by
    change Option.elim _ _ _ = _
    rw [Equiv.optionSubtypeNe_symm_self]
    rfl
  have hR1 : ∀ u i (h : i ≠ i₀), R u i = e ⟨i, h⟩ := fun u i h => by
    change Option.elim _ _ _ = _
    rw [Equiv.optionSubtypeNe_symm_of_ne h]
    rfl
  have row_update_eq : ∀ u, R u = (R 0).updateRow i₀ u := fun u => by
    ext i j
    by_cases h : i = i₀
    · subst h
      simp [r_nonneg]
    · rw [Matrix.updateRow_ne h, hR1 _ _ h, hR1 _ _ h]
  have det_bound_divisibility : ∀ u, (R u).det = ∑ β, u β * (R (Pi.single β 1)).det := fun u => by
    rw [row_update_eq u, det_update_row_expand]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← row_update_eq]
  set w : ι → F := fun β => (R (Pi.single β 1)).det with hw
  have height_bound_bilinear : ∀ r ∈ b, r ⬝ᵥ w = 0 := fun r hr => by
    let i : {i // i ≠ i₀} := e.symm ⟨r, hr⟩
    have h0 : (R r).det = 0 := Matrix.det_zero_of_row_eq (Ne.symm i.2) (by
      rw [r_nonneg, hR1 _ _ i.2]
      simp [i])
    rw [det_bound_divisibility] at h0
    simpa [dotProduct, w] using h0
  have h_deformation : ∀ u ∈ Submodule.span F b, u ⬝ᵥ w = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx => exact height_bound_bilinear x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h_submodule_le : A.mulVec w = 0 := funext fun l => by
    have hl : (fun j => A l j) ∈ Submodule.span F b := by
      rw [h_li]
      exact Submodule.subset_span ⟨l, rfl⟩
    simpa [Matrix.mulVec] using h_deformation _ hl
  obtain ⟨c, hc⟩ := has_deriv_at_smul_single w h_submodule_le
  have hnot : ∃ β₀, (Pi.single β₀ 1 : ι → F) ∉ Submodule.span F b := by
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
    have htop : Submodule.span F b = ⊤ := by
      rw [eq_top_iff]
      intro u _
      rw [pi_eq_sum_univ u]
      refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
      convert cubic_diophantine_bound_for_helper_fn β using 1
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hrank
    omega
  obtain ⟨β₀, hβ₀⟩ := hnot
  have hw0 : w β₀ ≠ 0 := by
    have hli : LinearIndependent F fun i => R (Pi.single β₀ 1) i := by
      rw [← linearIndependent_equiv (Equiv.optionSubtypeNe i₀)]
      have h_sum_elim_eq : ((fun i => R (Pi.single β₀ 1) i) ∘ Equiv.optionSubtypeNe i₀) =
          fun o => Option.casesOn' o (Pi.single β₀ 1) fun k => (e k : ι → F) := by
        funext o
        cases o with
        | none => simp [r_nonneg]
        | some k => simp [hR1 _ _ k.2]
      rw [h_sum_elim_eq, linearIndependent_option']
      refine ⟨lin_indep_witness.comp e e.injective, ?_⟩
      have hr : Set.range (fun k => (e k : ι → F)) = b := by
        rw [show (fun k => (e k : ι → F)) = Subtype.val ∘ e from rfl, EquivLike.range_comp,
          Subtype.range_coe]
      rwa [hr]
    have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hli
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
    exact hu
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hw0
    simpa using congrFun hc β₀
  refine ⟨c, hc0, fun β => ⟨R (Pi.single β 1), fun i j => ?_, ?_⟩⟩
  · by_cases h : i = i₀
    · subst h
      rw [r_nonneg]
      by_cases hj : j = β
      · subst hj
        simp
      · simp [hj]
    · rw [hR1 _ _ h]
      obtain ⟨l, hl⟩ := h_lin_indep_2 (e ⟨i, h⟩).2
      exact Or.inr (Or.inr ⟨l, by rw [← hl]⟩)
  · have := congrFun hc β
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]

private lemma ht_zero_eq_zero_height_growth_bounds_4 : ht (0 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]

private lemma ht_one_eq_zero_height_growth_bounds_4 : ht (1 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_one]

open resultant_degree_bounds_3 in
lemma primitive_poly_height_bound {K : Type} [Field K] [Algebra F K] (G : F[X][X]) (t y : K) (n : ℕ)
    (hM : entropy_axioms_full G t y) (hP : G.IsPrimitive) (hD : bounded_bivariate_polynomial G n) (p : Fin (2 * n ^ 2 + 1) → F × F)
    (hinj : Function.Injective (Prod.fst ∘ p)) (hp : ∀ l, G.evalEval (p l).1 (p l).2 = 0) (h : ℝ)
    (h0 : 0 ≤ h)
    (hh : ∀ l, ht (p l).1 ≤ h ∧ ht (p l).2 ≤ h) :
    ∃ (c : F) (N : ℕ), c ≠ 0 ∧ N ≤ (n + 1) ^ 2 ∧
      max_coeff_nat_abs (C (C c) * G) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * h) + 1)) := by
  classical
  set d := G.natDegree
  have h_min_spec : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  obtain ⟨i₀, hi₀, hmax⟩ :=
    G.support.exists_max_image (fun i => (G.coeff i).natDegree) (support_nonempty.mpr h_min_spec)
  set e := (G.coeff i₀).natDegree
  have he : ∀ i, (G.coeff i).natDegree ≤ e := fun i => by
    by_cases hi : i ∈ G.support
    · exact hmax i hi
    · simp [notMem_support_iff.mp hi]
  have lift_zeros_mod_nilpotent : e ≤ n := hD.2 i₀
  have hdn : d ≤ n := hD.1
  have moller_character_formula : d ≠ 0 := hM.natDegree_pos.ne'
  let A : Matrix (Fin (2 * n ^ 2 + 1)) (Fin ((d + 1) * (e + 1))) F := .of fun l c =>
    (p l).1 ^ ((finProdFinEquiv.symm c).2 : ℕ) * (p l).2 ^ ((finProdFinEquiv.symm c).1 : ℕ)
  have hA : ∀ w, A.mulVec w = fun l => (bivariate_poly_from_flat_coefficients d e w).evalEval (p l).1 (p l).2 := fun w => by
    ext l
    simp only [Matrix.mulVec, dotProduct, bivariate_poly_eval_eval]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [A]
  let v : Fin ((d + 1) * (e + 1)) → F := fun c =>
    (G.coeff (finProdFinEquiv.symm c).1).coeff (finProdFinEquiv.symm c).2
  have boolean_component_weight : bivariate_poly_from_flat_coefficients d e v = G := by
    ext i j
    by_cases hi : i ≤ d
    · by_cases hj : j ≤ e
      · have := bivariate_poly_coeff_extract_resultant_degree_bounds_2 v ⟨i, by omega⟩ ⟨j, by omega⟩
        simp only [v, Equiv.symm_apply_apply] at this
        exact this
      · rw [coeff_eq_zero_of_natDegree_lt ((bivariate_poly_coeff_natDegree_le_e v i).trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega))]
    · rw [coeff_eq_zero_of_natDegree_lt ((bivariate_poly_natDegree_le_d v).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (show d < i by omega)]
  have cons_le_sum_pairs : v ≠ 0 := fun h => h_min_spec (by rw [← boolean_component_weight, h]; simp [bivariate_poly_from_flat_coefficients])
  have has_deriv_at_smul_single : ∀ w, A.mulVec w = 0 → ∃ a : F, w = a • v := by
    intro w hw
    rw [hA] at hw
    have hR : resultant G (bivariate_poly_from_flat_coefficients d e w) d d = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
        (fun l => resultant_vanishes_at_common_root _ _ moller_character_formula le_rfl (bivariate_poly_natDegree_le_d w) (hp l)
          (congrFun hw l)) ?_
      calc (resultant G (bivariate_poly_from_flat_coefficients d e w) d d).natDegree ≤ (d + d) * e :=
            resultant_degree_bound_resultant_degree_bounds_2 _ _ _ _ he (bivariate_poly_coeff_natDegree_le_e w)
        _ ≤ 2 * n ^ 2 := by nlinarith
        _ < Fintype.card (Fin (2 * n ^ 2 + 1)) := by simp
    obtain ⟨a, ha⟩ := primitive_poly_resultant_zero_implies_scalar_multiple hM hP ⟨i₀, mem_support_iff.mp hi₀, rfl⟩
      (bivariate_poly_natDegree_le_d w) (bivariate_poly_coeff_natDegree_le_e w) hR
    refine ⟨a, funext fun c => ?_⟩
    have := bivariate_poly_coeff_extract_resultant_degree_bounds_2 w (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, ha] at this
    simpa [v, coeff_C_mul] using this.symm
  have hAv : A.mulVec v = 0 := by
    rw [hA, boolean_component_weight]
    ext l
    exact hp l
  obtain ⟨c, hc0, hc⟩ := kernel_vector_det_factorization A v cons_le_sum_pairs hAv has_deriv_at_smul_single
  have aux_result : 0 ≤ 2 * (n : ℝ) * h := by positivity
  have hentry : ∀ l β, ht (A l β) ≤ 2 * n * h := fun l β => by
    have ha : (((finProdFinEquiv.symm β).2 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.lt_succ_iff.mp (finProdFinEquiv.symm β).2.2).trans lift_zeros_mod_nilpotent
    have hb : (((finProdFinEquiv.symm β).1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.lt_succ_iff.mp (finProdFinEquiv.symm β).1.2).trans hdn
    refine (ht_mul_le_add_integral_point_heights _ _).trans ?_
    simp only [height_pow_homogeneous]
    have h1 := mul_le_mul ha (hh l).1 (ht_nonneg_heights_valuations_kahler_3 _) (Nat.cast_nonneg n)
    have h2 := mul_le_mul hb (hh l).2 (ht_nonneg_heights_valuations_kahler_3 _) (Nat.cast_nonneg n)
    linarith
  have hbound : ∀ β, ht (c * v β) ≤ (((d + 1) * (e + 1) : ℕ) : ℝ) ^ ((d + 1) * (e + 1)) *
          (((d + 1) * (e + 1) : ℕ) * (2 * n * h) + 1) := by
    intro β
    obtain ⟨D, hD', h_entropy_bound_4⟩ := hc β
    rw [h_entropy_bound_4]
    have := ht_matrix_det_bound D (2 * n * h) aux_result (fun i j => by
      rcases hD' i j with h1 | h1 | ⟨l, h1⟩
      · rw [h1, ht_zero_eq_zero_height_growth_bounds_4]
        exact aux_result
      · rw [h1, ht_one_eq_zero_height_growth_bounds_4]
        exact aux_result
      · rw [h1]
        exact hentry l j)
    simpa only [Fintype.card_fin] using this
  refine ⟨c, (d + 1) * (e + 1), hc0, ?_, ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsupp : (C (C c) * G).support ⊆ Finset.range (d + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_natDegree_of_mem_supp i hi).trans (natDegree_C_mul_le _ _)))
  have support_subset_insert : ∀ i, ((C (C c) * G).coeff i).support ⊆ Finset.range (e + 1) := fun i j hj => by
    rw [coeff_C_mul] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp j hj).trans
      ((natDegree_C_mul_le _ _).trans (he i))))
  have log_height_bound_2 : ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (e + 1),
      ht (((C (C c) * G).coeff i).coeff j) ≤ (((d + 1) * (e + 1) : ℕ) : ℝ) ^ ((d + 1) * (e + 1)) *
          (((d + 1) * (e + 1) : ℕ) * (2 * n * h) + 1) := by
    intro i hi j hj
    have hi' : i < d + 1 := Finset.mem_range.mp hi
    have hj' : j < e + 1 := Finset.mem_range.mp hj
    have := hbound (finProdFinEquiv (⟨i, hi'⟩, ⟨j, hj'⟩))
    simp only [v, Equiv.symm_apply_apply] at this
    rw [coeff_C_mul, coeff_C_mul]
    exact this
  calc max_coeff_nat_abs (C (C c) * G)
      ≤ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ ((C (C c) * G).coeff i).support,
          ht (((C (C c) * G).coeff i).coeff j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun i _ _ =>
          Finset.sum_nonneg fun j _ => ht_nonneg_heights_valuations_kahler_3 _
    _ ≤ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
          ht (((C (C c) * G).coeff i).coeff j) :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (support_subset_insert i) fun j _ _ => ht_nonneg_heights_valuations_kahler_3 _
    _ ≤ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
          (((d + 1) * (e + 1) : ℕ) : ℝ) ^ ((d + 1) * (e + 1)) *
          (((d + 1) * (e + 1) : ℕ) * (2 * n * h) + 1) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => log_height_bound_2 i hi j hj
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end measure_minkowski_constructions

end height_growth_bounds_2
end valuation_height_bounds_4.heights_valuations_kahler
