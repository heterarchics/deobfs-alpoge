module
public import Proofs.hecke_operator_q_series

@[expose] public section

namespace valuation_height_bounds_4

open CongruenceSubgroup Matrix Matrix.GeneralLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

private lemma equiv_permutation_existence {G ι : Type*} [Group G] [Finite ι] (Γ : Subgroup G)
    (S : Set G) (α : ι → G) (X X' : G) (hα : ∀ i, α i ∈ S)
    (hcomp : ∀ β ∈ S, ∃ i, ∃ γ ∈ Γ, β = γ * α i)
    (hdisj : ∀ i k, ∀ γ ∈ Γ, α i = γ * α k → i = k)
    (h_remaining_cond : ∀ β ∈ S, ∃ β' ∈ S, X * β = β' * X')
    (h_set_membership : ∀ β ∈ S, ∃ β' ∈ S, X * β' = β * X')
    (hnorm : ∀ β ∈ S, ∀ γ ∈ Γ, γ * β ∈ S → ∃ γ' ∈ Γ, X * γ = γ' * X) :
    ∃ π : ι ≃ ι, ∀ i, ∃ γ ∈ Γ, X * α i = γ * α (π i) * X' := by
  have key : ∀ i, ∃ k, ∃ γ ∈ Γ, X * α i = γ * α k * X' := by
    intro i
    obtain ⟨β, hβ, beta_exists⟩ := h_remaining_cond _ (hα i)
    obtain ⟨k, γ, hγ, rfl⟩ := hcomp β hβ
    exact ⟨k, γ, hγ, beta_exists⟩
  choose π γ hγ hπ using key
  have hsurj : Function.Surjective π := by
    intro k
    obtain ⟨β, hβ, beta_exists⟩ := h_set_membership _ (hα k)
    obtain ⟨i, δ, hδ, rfl⟩ := hcomp β hβ
    obtain ⟨δ', h_delta_prime_bound, h_norm_bound_14⟩ := hnorm _ (hα i) δ hδ hβ
    have h1 : α k * X' = δ' * γ i * α (π i) * X' :=
      calc α k * X' = X * (δ * α i) := beta_exists.symm
        _ = (X * δ) * α i := (mul_assoc _ _ _).symm
        _ = δ' * (X * α i) := by rw [h_norm_bound_14, mul_assoc]
        _ = δ' * γ i * α (π i) * X' := by rw [hπ i]; simp only [mul_assoc]
    exact ⟨i, (hdisj k (π i) (δ' * γ i) (Γ.mul_mem h_delta_prime_bound (hγ i)) (mul_right_cancel h1)).symm⟩
  exact ⟨Equiv.ofBijective π (Finite.surjective_iff_bijective.mp hsurj),
    fun i => ⟨γ i, hγ i, hπ i⟩⟩

private lemma sum_slash_action_permutation {ι : Type*} [Fintype ι] (Γ : Subgroup (GL (Fin 2) ℝ))
    (F : ℍ → ℂ) (hF : ∀ γ ∈ Γ, F ∣[(2 : ℤ)] γ = F) (α : ι → GL (Fin 2) ℝ)
    (X X' : GL (Fin 2) ℝ) (π : ι ≃ ι) (hπ : ∀ i, ∃ γ ∈ Γ, X * α i = γ * α (π i) * X') :
    ∑ i, (F ∣[(2 : ℤ)] X) ∣[(2 : ℤ)] α i = (∑ i, F ∣[(2 : ℤ)] α i) ∣[(2 : ℤ)] X' := by
  have h1 : ∀ i, (F ∣[(2 : ℤ)] X) ∣[(2 : ℤ)] α i = (F ∣[(2 : ℤ)] α (π i)) ∣[(2 : ℤ)] X' := by
    intro i
    obtain ⟨γ, hγ, he⟩ := hπ i
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, SlashAction.slash_mul, hF γ hγ]
  simp_rw [h1]
  rw [Equiv.sum_comp π (fun i => (F ∣[(2 : ℤ)] α i) ∣[(2 : ℤ)] X')]
  rw [SlashAction.sum_slash]

private def matrix_property_def (h t : ℕ) (e : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 = e ∧ (h : ℤ) ^ 3 * t ∣ A 1 0 ∧ ((A 0 0 : ℤ) : ZMod h) = 1 ∧
    ((A 1 1 : ℤ) : ZMod h) = e

private noncomputable def upper_unipotent_matrix_valuation_height_bounds_5_4 (h : ℕ) (r : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (r : ℝ) / h; 0, 1]

private noncomputable def lower_unipotent_matrix_valuation_height_bounds_5_4 (h t : ℕ) (p : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; (p : ℝ) * ((h : ℝ) ^ 2 * t), 1]

private lemma upper_conjugation_factorization (h t : ℕ) (hh : h ≠ 0) (e r : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : matrix_property_def h t e A) :
    ∃ B, matrix_property_def h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      upper_unipotent_matrix_valuation_height_bounds_5_4 h r * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * upper_unipotent_matrix_valuation_height_bounds_5_4 h (r * e) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨det_bound_divisibility, ⟨m, hm⟩, ha, hd⟩ := hA
  change a * d - b * c = e at det_bound_divisibility; change c = (h : ℤ) ^ 3 * t * m at hm
  change ((a : ℤ) : ZMod h) = 1 at ha; change ((d : ℤ) : ZMod h) = e at hd
  obtain ⟨w, hw⟩ : (h : ℤ) ∣ d - e * a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ha, hd]; ring
  obtain rfl : d = e * a + h * w := by linear_combination hw
  subst hm
  refine ⟨!![a + r * (h ^ 2 * t * m), b + r * w - r ^ 2 * e * (h * t * m);
    h ^ 3 * t * m, e * a + h * w - r * e * (h ^ 2 * t * m)], ⟨?_, ⟨m, rfl⟩, ?_, ?_⟩,
    ⟨r * m, ?_⟩, ?_⟩
  · change (a + r * (h ^ 2 * t * m)) * (e * a + h * w - r * e * (h ^ 2 * t * m)) -
      (b + r * w - r ^ 2 * e * (h * t * m)) * (h ^ 3 * t * m) = e
    linear_combination det_bound_divisibility
  · change (((a + r * (h ^ 2 * t * m) : ℤ)) : ZMod h) = 1
    push_cast; simp [ha]
  · change (((e * a + h * w - r * e * (h ^ 2 * t * m) : ℤ)) : ZMod h) = e
    push_cast; simp [ha]
  · change a + r * (h ^ 2 * t * m) - a = _; ring
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper_unipotent_matrix_valuation_height_bounds_5_4, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private lemma lower_conjugation_factorization (h t : ℕ) (e e' p : ℤ) (hee : ((e * e' : ℤ) : ZMod h) = 1)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : matrix_property_def h t e A) :
    ∃ B, matrix_property_def h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      lower_unipotent_matrix_valuation_height_bounds_5_4 h t p * A.map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * lower_unipotent_matrix_valuation_height_bounds_5_4 h t (p * e') := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨det_bound_divisibility, ⟨m, hm⟩, ha, hd⟩ := hA
  change a * d - b * c = e at det_bound_divisibility; change c = (h : ℤ) ^ 3 * t * m at hm
  change ((a : ℤ) : ZMod h) = 1 at ha; change ((d : ℤ) : ZMod h) = e at hd
  obtain ⟨z, hz⟩ : (h : ℤ) ∣ a - e' * d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; push_cast at hee; rw [ha, hd]
    linear_combination -hee
  subst hm
  refine ⟨!![a - p * e' * (h ^ 2 * t) * b, b;
      h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b,
      d + p * (h ^ 2 * t) * b], ⟨?_, ⟨m + p * z - p ^ 2 * e' * h * t * b, ?_⟩, ?_, ?_⟩,
    ⟨-(p * e' * b), ?_⟩, ?_⟩
  · change (a - p * e' * (h ^ 2 * t) * b) * (d + p * (h ^ 2 * t) * b) -
      b * (h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b) = e
    linear_combination det_bound_divisibility
  · change h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b = _
    linear_combination (p * h ^ 2 * t) * hz
  · change ((a - p * e' * (h ^ 2 * t) * b : ℤ) : ZMod h) = 1
    push_cast; simp [ha]
  · change ((d + p * (h ^ 2 * t) * b : ℤ) : ZMod h) = e
    push_cast; simp [hd]
  · change a - p * e' * (h ^ 2 * t) * b - a = _; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower_unipotent_matrix_valuation_height_bounds_5_4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma combined_upper_lower_conjugation (h t : ℕ) (hh : h ≠ 0) (e e' r p : ℤ)
    (hee : ((e * e' : ℤ) : ZMod h) = 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : matrix_property_def h t e A) :
    ∃ B, matrix_property_def h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      upper_unipotent_matrix_valuation_height_bounds_5_4 h r * lower_unipotent_matrix_valuation_height_bounds_5_4 h t p * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * (upper_unipotent_matrix_valuation_height_bounds_5_4 h (r * e) * lower_unipotent_matrix_valuation_height_bounds_5_4 h t (p * e')) := by
  obtain ⟨B₁, hB₁, h_conj_factor, h_factor_3⟩ := lower_conjugation_factorization h t e e' p hee A hA
  obtain ⟨B₂, hB₂, h_upper_conj, conjugation_factorization⟩ := upper_conjugation_factorization h t hh e r B₁ hB₁
  refine ⟨B₂, hB₂, by have := dvd_add h_upper_conj h_conj_factor; rwa [sub_add_sub_cancel] at this, ?_⟩
  rw [mul_assoc, h_factor_3, ← mul_assoc, conjugation_factorization, mul_assoc]

private lemma reversed_lower_upper_conjugation (h t : ℕ) (hh : h ≠ 0) (e e' r p : ℤ)
    (hee : ((e * e' : ℤ) : ZMod h) = 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : matrix_property_def h t e A) :
    ∃ B, matrix_property_def h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      lower_unipotent_matrix_valuation_height_bounds_5_4 h t p * upper_unipotent_matrix_valuation_height_bounds_5_4 h r * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * (lower_unipotent_matrix_valuation_height_bounds_5_4 h t (p * e') * upper_unipotent_matrix_valuation_height_bounds_5_4 h (r * e)) := by
  obtain ⟨B₁, hB₁, h_conj_factor, h_factor_3⟩ := upper_conjugation_factorization h t hh e r A hA
  obtain ⟨B₂, hB₂, h_upper_conj, conjugation_factorization⟩ := lower_conjugation_factorization h t e e' p hee B₁ hB₁
  refine ⟨B₂, hB₂, by have := dvd_add h_upper_conj h_conj_factor; rwa [sub_add_sub_cancel] at this, ?_⟩
  rw [mul_assoc, h_factor_3, ← mul_assoc, conjugation_factorization, mul_assoc]

private lemma upper_triangular_product_is_identity (h t : ℕ) (hh : h ≠ 0) (r p : ℤ) :
    upper_unipotent_matrix_valuation_height_bounds_5_4 h r * lower_unipotent_matrix_valuation_height_bounds_5_4 h t p * (lower_unipotent_matrix_valuation_height_bounds_5_4 h t (-p) * upper_unipotent_matrix_valuation_height_bounds_5_4 h (-r)) =
      1 ∧ lower_unipotent_matrix_valuation_height_bounds_5_4 h t (-p) * upper_unipotent_matrix_valuation_height_bounds_5_4 h (-r) *
        (upper_unipotent_matrix_valuation_height_bounds_5_4 h r * lower_unipotent_matrix_valuation_height_bounds_5_4 h t p) = 1 := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp [upper_unipotent_matrix_valuation_height_bounds_5_4, lower_unipotent_matrix_valuation_height_bounds_5_4, Matrix.mul_apply,
      Fin.sum_univ_two]; try field_simp; try ring)

private lemma gamma0_membership_iff_lower_left_div (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma mapGL_real_coe_eq_map_int_to_real (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; ext i j; simp

private lemma int_matrix_map_mul_compat (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map ((↑) : ℤ → ℝ) = A.map (↑) * B.map (↑) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperRightHom_pow_coe_eq (h j : ℕ) :
    ((upperRightHom ((h : ℝ)⁻¹) ^ j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      upper_unipotent_matrix_valuation_height_bounds_5_4 h j := by
  rw [← AddChar.map_nsmul_eq_pow, upperRightHom_apply]
  ext i k; fin_cases i <;> fin_cases k <;> simp [upper_unipotent_matrix_valuation_height_bounds_5_4, div_eq_mul_inv]

private lemma pow_coe_eq (h t k : ℕ) :
    (((lower_unipotent_matrix_valuation_height_bounds_5_3 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ k : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = lower_unipotent_matrix_valuation_height_bounds_5_4 h t k := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [lower_unipotent_matrix_valuation_height_bounds_5_4]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih, show ((lower_unipotent_matrix_valuation_height_bounds_5_3 (h ^ 2 * t) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = _ from mapGL_real_coe_eq_map_int_to_real _]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [lower_unipotent_matrix_valuation_height_bounds_5_4, lower_unipotent_matrix_valuation_height_bounds_5_3, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private def integer_matrix_from_option (h l : ℕ) (g : SL(2, ℤ)) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![l * g 0 0, g 0 1; l * g 1 0, g 1 1]
  | some x => !![1, h * x; 0, l]

private noncomputable def real_GL_matrix_from_option (h l : ℕ) (g : SL(2, ℤ)) : Option (Fin l) → GL (Fin 2) ℝ
  | none => (g : GL (Fin 2) ℝ) * upper_triangular_gl2_matrix l 0 1
  | some x => upper_triangular_gl2_matrix 1 ((h * x : ℕ) : ℝ) l

private lemma real_GL_from_option_coe_eq_int_map (h l : ℕ) (hl : l ≠ 0) (g : SL(2, ℤ)) (o : Option (Fin l)) :
    ((real_GL_matrix_from_option h l g o : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (integer_matrix_from_option h l g o).map ((↑) : ℤ → ℝ) := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  cases o with
  | none =>
    rw [real_GL_matrix_from_option, Units.val_mul,
      show ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = _ from mapGL_real_coe_eq_map_int_to_real g]
    simp only [integer_matrix_from_option, upper_triangular_gl2_matrix,
      show ¬ (l : ℝ) * 1 = 0 by simpa using hl', ↓reduceDIte]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | some x =>
    simp only [real_GL_matrix_from_option, integer_matrix_from_option, upper_triangular_gl2_matrix,
      show ¬ (1 : ℝ) * l = 0 by simpa using hl', ↓reduceDIte]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mkOfDetNeZero]

private def target_set_valuation_height_bounds_5 (h t l : ℕ) : Set (GL (Fin 2) ℝ) :=
  {β | ∃ A : Matrix (Fin 2) (Fin 2) ℤ, matrix_property_def h t l A ∧ (l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ A 0 0) ∧
    (β : Matrix (Fin 2) (Fin 2) ℝ) = A.map ((↑) : ℤ → ℝ)}

private noncomputable def int_matrix_to_GL2R (A : Matrix (Fin 2) (Fin 2) ℤ) : GL (Fin 2) ℝ :=
  if hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 then 1 else
    mkOfDetNeZero (A.map ((↑) : ℤ → ℝ)) (by
      rw [Matrix.det_fin_two]; simp only [Fin.isValue, map_apply, ne_eq]; exact_mod_cast hA)

private lemma int_matrix_to_GL2R_coe_eq_map (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) :
    ((int_matrix_to_GL2R A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = A.map ((↑) : ℤ → ℝ) := by
  simp only [int_matrix_to_GL2R, hA, ↓reduceDIte]; rfl

private lemma in_target_set (h t l l' : ℕ) (hl : l.Prime) (hll' : ((l * l' : ℕ) : ZMod h) = 1)
    (g : SL(2, ℤ)) (hg : g ∈ Gamma0 (h ^ 3 * t)) (hgl : ((g 0 0 : ℤ) : ZMod h) = l')
    (o : Option (Fin l)) (ho : o = none → ¬ l ∣ h ^ 3 * t) : real_GL_matrix_from_option h l g o ∈ target_set_valuation_height_bounds_5 h t l := by
  refine ⟨integer_matrix_from_option h l g o, ?_, ?_, real_GL_from_option_coe_eq_int_map h l hl.ne_zero g o⟩
  · cases o with
    | none =>
      have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.det_coe
      have hc : (h : ℤ) ^ 3 * t ∣ g 1 0 := by simpa using (gamma0_membership_iff_lower_left_div _ g).1 hg
      have hc' : ((g 1 0 : ℤ) : ZMod h) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_trans ⟨(h : ℤ) ^ 2 * t, by ring⟩ hc
      have h1 : ((l' : ℕ) : ZMod h) * ((g 1 1 : ℤ) : ZMod h) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod h) det_bound_divisibility
        push_cast at this; rw [hc', mul_zero, sub_zero, hgl] at this; exact this
      push_cast at hll'
      refine ⟨?_, ?_, ?_, ?_⟩
      · change l * g 0 0 * g 1 1 - g 0 1 * (l * g 1 0) = l; linear_combination (l : ℤ) * det_bound_divisibility
      · change _ ∣ (l : ℤ) * g 1 0; exact dvd_mul_of_dvd_right hc _
      · change (((l : ℤ) * g 0 0 : ℤ) : ZMod h) = 1; push_cast; rw [hgl]; exact hll'
      · change ((g 1 1 : ℤ) : ZMod h) = ((l : ℤ) : ZMod h)
        push_cast
        linear_combination (-((g 1 1 : ℤ) : ZMod h)) * hll' + (l : ZMod h) * h1
    | some x =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 1 * (l : ℤ) - h * x * 0 = l; ring
      · change _ ∣ (0 : ℤ); exact dvd_zero _
      · change ((1 : ℤ) : ZMod h) = 1; simp
      · rfl
  · intro w_bound
    cases o with
    | none => exact absurd w_bound (ho rfl)
    | some x =>
      change ¬ (l : ℤ) ∣ 1
      exact_mod_cast hl.not_dvd_one

private lemma target_set_elements_decompose (h t l : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) (g : SL(2, ℤ))
    (hg : g ∈ Gamma0 (h ^ 3 * t)) (β : GL (Fin 2) ℝ) (hβ : β ∈ target_set_valuation_height_bounds_5 h t l) :
    ∃ o : Option (Fin l), (o = none → ¬ l ∣ h ^ 3 * t) ∧
      ∃ γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ),
        β = γ * real_GL_matrix_from_option h l g o := by
  obtain ⟨A, hA, hA', beta_le_a⟩ := hβ
  have hg' : (h : ℤ) ^ 3 * t ∣ g 1 0 := by simpa using (gamma0_membership_iff_lower_left_div _ g).1 hg
  suffices H : ∃ o : Option (Fin l), (o = none → ¬ l ∣ h ^ 3 * t) ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℤ, G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 ∧
        (h : ℤ) ^ 3 * t ∣ G 1 0 ∧ A = G * integer_matrix_from_option h l g o by
    obtain ⟨o, ho, G, hG, h_continuous_on_2, g_norm_bound⟩ := H
    have h_extension : (G : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hG
    refine ⟨o, ho, Matrix.SpecialLinearGroup.mapGL ℝ (⟨G, h_extension⟩ : SL(2, ℤ)),
      Subgroup.mem_map.2 ⟨(⟨G, h_extension⟩ : SL(2, ℤ)),
        (gamma0_membership_iff_lower_left_div _ _).2 (by push_cast; exact h_continuous_on_2), rfl⟩,
      ?_⟩
    apply Units.ext
    rw [Units.val_mul, beta_le_a, real_GL_from_option_coe_eq_int_map h l hl.ne_zero g o, g_norm_bound, int_matrix_map_mul_compat]
    congr 1
  have := Fact.mk hl
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨det_bound_divisibility, hc, -, -⟩ := hA
  change a * d - b * c = l at det_bound_divisibility
  change (h : ℤ) ^ 3 * t ∣ c at hc
  change l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ a at hA'
  have h_last_bound : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  by_cases hac : (l : ℤ) ∣ a ∧ (l : ℤ) ∣ c
  · obtain ⟨⟨a₁, rfl⟩, ⟨c₁, rfl⟩⟩ := hac
    have w_bound : ¬ l ∣ h ^ 3 * t := fun w_bound => hA' w_bound (dvd_mul_right _ _)
    have hc₁ : (h : ℤ) ^ 3 * t ∣ c₁ := by
      have hcop : IsCoprime ((h : ℤ) ^ 3 * t) (l : ℤ) := by
        rw [show ((h : ℤ) ^ 3 * t) = ((h ^ 3 * t : ℕ) : ℤ) by push_cast; ring,
          Nat.isCoprime_iff_coprime]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 w_bound)
      exact hcop.dvd_of_dvd_mul_left hc
    have h_det_eq_5 : a₁ * d - b * c₁ = 1 := by
      apply mul_left_cancel₀ h_last_bound; linear_combination det_bound_divisibility
    have hg1 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.det_coe
    refine ⟨none, fun _ => w_bound, !![a₁ * g 1 1 - b * g 1 0, -(a₁ * g 0 1) + b * g 0 0;
      c₁ * g 1 1 - d * g 1 0, -(c₁ * g 0 1) + d * g 0 0], ?_, ?_, ?_⟩
    · change (a₁ * g 1 1 - b * g 1 0) * (-(c₁ * g 0 1) + d * g 0 0) -
        (-(a₁ * g 0 1) + b * g 0 0) * (c₁ * g 1 1 - d * g 1 0) = 1
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * h_det_eq_5 + hg1
    · change _ ∣ c₁ * g 1 1 - d * g 1 0
      exact dvd_sub (dvd_mul_of_dvd_left hc₁ _) (dvd_mul_of_dvd_right hg' _)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [integer_matrix_from_option, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (-((l : ℤ) * a₁)) * hg1
      · linear_combination (-b) * hg1
      · linear_combination (-((l : ℤ) * c₁)) * hg1
      · linear_combination (-d) * hg1
  · have height_bound_with_discriminant_height_and_lattice_definitions : (h : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hlh
    have h_ad_eq_bc : (a : ZMod l) * d - b * c = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod l) det_bound_divisibility
      push_cast at this; rw [this]; exact ZMod.natCast_self l
    obtain ⟨z, hxb, hxd⟩ : ∃ z : ZMod l, (b : ZMod l) = h * z * a ∧ (d : ZMod l) = h * z * c := by
      by_cases ha : (a : ZMod l) = 0
      · have hc0 : (c : ZMod l) ≠ 0 := by
          intro hc0; apply hac
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 ha,
            (ZMod.intCast_zmod_eq_zero_iff_dvd c l).1 hc0⟩
        refine ⟨d / (h * c), ?_, ?_⟩
        · rw [ha, mul_zero]; rw [ha, zero_mul, zero_sub, neg_eq_zero] at h_ad_eq_bc
          exact (mul_eq_zero.1 h_ad_eq_bc).resolve_right hc0
        · field_simp
      · refine ⟨b / (h * a), ?_, ?_⟩
        · field_simp
        · field_simp; linear_combination h_ad_eq_bc
    have hxl := ZMod.val_lt z
    obtain ⟨b₁, hb₁⟩ : (l : ℤ) ∣ b - h * (z.val : ℤ) * a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hxb]; ring
    obtain ⟨d₁, hd₁⟩ : (l : ℤ) ∣ d - h * (z.val : ℤ) * c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hxd]; ring
    generalize z.val = x at hxl hb₁ hd₁
    refine ⟨some ⟨x, hxl⟩, by simp, !![a, b₁; c, d₁], ?_, hc, ?_⟩
    · change a * d₁ - b₁ * c = 1
      apply mul_left_cancel₀ h_last_bound
      linear_combination det_bound_divisibility - a * hd₁ + c * hb₁
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [integer_matrix_from_option, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hb₁
      · linear_combination hd₁

private lemma option_index_unique (h t l : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) (g : SL(2, ℤ))
    (o o' : Option (Fin l)) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (term_osfysw : real_GL_matrix_from_option h l g o = γ * real_GL_matrix_from_option h l g o') : o = o' := by
  obtain ⟨G', -, rfl⟩ := Subgroup.mem_map.1 hγ
  set G : Matrix (Fin 2) (Fin 2) ℤ := G'.1 with h_zero
  have hG : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact G'.det_coe
  have he : integer_matrix_from_option h l g o = G * integer_matrix_from_option h l g o' := by
    apply Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective
    have := congrArg (fun β : GL (Fin 2) ℝ => (β : Matrix (Fin 2) (Fin 2) ℝ)) term_osfysw
    simp only [Units.val_mul, real_GL_from_option_coe_eq_int_map h l hl.ne_zero, mapGL_real_coe_eq_map_int_to_real] at this
    dsimp only
    rw [this, int_matrix_map_mul_compat]
  clear_value G
  have block_matrix_product_first_entry := congrFun (congrFun he 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun he 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun he 1) 0
  have l_ne_one : ¬ (l : ℤ) ∣ 1 := by exact_mod_cast hl.not_dvd_one
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some y =>
      simp only [integer_matrix_from_option, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero] at block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      exact absurd ⟨g 0 0 * G 1 1 - G 0 1 * g 1 0,
        by linear_combination -hG - G 1 1 * block_matrix_product_first_entry + G 0 1 * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant⟩ l_ne_one
  | some x =>
    cases o' with
    | none =>
      simp only [integer_matrix_from_option, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, cons_val_one] at block_matrix_product_first_entry
      exact absurd ⟨G 0 0 * g 0 0 + G 0 1 * g 1 0, by linear_combination block_matrix_product_first_entry⟩ l_ne_one
    | some y =>
      simp only [integer_matrix_from_option, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero] at block_matrix_product_first_entry h_upper_unipotent_apply
      have hdvd : (l : ℤ) ∣ (h : ℤ) * ((x : ℤ) - y) :=
        ⟨G 0 1, by linear_combination h_upper_unipotent_apply - (h * y : ℤ) * block_matrix_product_first_entry⟩
      have hp := Nat.prime_iff_prime_int.mp hl
      rcases hp.dvd_or_dvd hdvd with h1 | h1
      · exact absurd (Int.natCast_dvd_natCast.mp h1) hlh
      · have := x.isLt; have := y.isLt
        have h2 : ((x : ℤ) - y) = 0 :=
          Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
        congr 1
        exact Fin.ext (by omega)

private lemma double_coset_surjectivity (h t l : ℕ) (hh : h ≠ 0) (hl : l.Prime) (hlh : ¬ l ∣ h) (e' r p : ℤ)
    (hee : (((l : ℤ) * e' : ℤ) : ZMod h) = 1) (X X' : GL (Fin 2) ℝ)
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = upper_unipotent_matrix_valuation_height_bounds_5_4 h r * lower_unipotent_matrix_valuation_height_bounds_5_4 h t p)
    (hX' : (X' : Matrix (Fin 2) (Fin 2) ℝ) =
      upper_unipotent_matrix_valuation_height_bounds_5_4 h (r * l) * lower_unipotent_matrix_valuation_height_bounds_5_4 h t (p * e')) :
    (∀ β ∈ target_set_valuation_height_bounds_5 h t l, ∃ β' ∈ target_set_valuation_height_bounds_5 h t l, X * β = β' * X') ∧
      ∀ β ∈ target_set_valuation_height_bounds_5 h t l, ∃ β' ∈ target_set_valuation_height_bounds_5 h t l, X * β' = β * X' := by
  have mk : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, (l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ A 0 0) →
      matrix_property_def h t l B → (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 →
        int_matrix_to_GL2R B ∈ target_set_valuation_height_bounds_5 h t l ∧ ((int_matrix_to_GL2R B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          B.map ((↑) : ℤ → ℝ) := by
    intro A B hA' hB hBA
    have hB0 : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by rw [hB.1]; exact_mod_cast hl.ne_zero
    refine ⟨⟨B, hB, fun w_bound hdvd => hA' w_bound ?_, int_matrix_to_GL2R_coe_eq_map B hB0⟩, int_matrix_to_GL2R_coe_eq_map B hB0⟩
    have hlt : (l : ℤ) ∣ t := by
      exact_mod_cast ((Nat.Prime.dvd_mul hl).1 w_bound).resolve_left
        (fun h3 => hlh (hl.dvd_of_dvd_pow h3))
    simpa using dvd_sub hdvd ((dvd_mul_of_dvd_right hlt _).trans hBA)
  refine ⟨fun β ⟨A, hA, hA', beta_le_a⟩ => ?_, fun β ⟨A, hA, hA', beta_le_a⟩ => ?_⟩
  · obtain ⟨B, hB, hBA, hBe⟩ := combined_upper_lower_conjugation h t hh l e' r p hee A hA
    obtain ⟨hmem, hcoe⟩ := mk A B hA' hB hBA
    refine ⟨int_matrix_to_GL2R B, hmem, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hX, beta_le_a, hX', hcoe, hBe]
  · obtain ⟨B, hB, hBA, hBe⟩ := reversed_lower_upper_conjugation h t hh l e' (-r) (-p) hee A hA
    obtain ⟨hmem, hcoe⟩ := mk A B hA' hB hBA
    refine ⟨int_matrix_to_GL2R B, hmem, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hX, beta_le_a, hX', hcoe]
    rw [neg_mul, neg_mul] at hBe
    have e := congrArg (fun N => upper_unipotent_matrix_valuation_height_bounds_5_4 h r * lower_unipotent_matrix_valuation_height_bounds_5_4 h t p * N *
      (upper_unipotent_matrix_valuation_height_bounds_5_4 h (r * l) * lower_unipotent_matrix_valuation_height_bounds_5_4 h t (p * e'))) hBe
    have c1 := (upper_triangular_product_is_identity h t hh r p).1
    have c2 := (upper_triangular_product_is_identity h t hh (r * l) (p * e')).2
    simp only [mul_assoc] at e c1 c2
    have h_card_bound_7 : ∀ N, upper_unipotent_matrix_valuation_height_bounds_5_4 h r * (lower_unipotent_matrix_valuation_height_bounds_5_4 h t p * (lower_unipotent_matrix_valuation_height_bounds_5_4 h t (-p) *
        (upper_unipotent_matrix_valuation_height_bounds_5_4 h (-r) * N))) = N := fun N => by
      simp only [← mul_assoc] at c1 ⊢; rw [c1, one_mul]
    rw [h_card_bound_7, c2, mul_one] at e
    simpa only [mul_assoc] using e.symm

private lemma existence_of_conjugating_gamma_in_gamma0 (h t l : ℕ) (hh : h ≠ 0) (r p : ℤ) (X : GL (Fin 2) ℝ)
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = upper_unipotent_matrix_valuation_height_bounds_5_4 h r * lower_unipotent_matrix_valuation_height_bounds_5_4 h t p)
    (β : GL (Fin 2) ℝ) (hβ : β ∈ target_set_valuation_height_bounds_5 h t l) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (h_house_bound : γ * β ∈ target_set_valuation_height_bounds_5 h t l) :
    ∃ γ' ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ), X * γ = γ' * X := by
  obtain ⟨A, hA, -, beta_le_a⟩ := hβ
  obtain ⟨A', hA', -, prime_avoidance⟩ := h_house_bound
  obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.1 hγ
  have h_continuous_on_2 : (h : ℤ) ^ 3 * t ∣ G 1 0 := by simpa using (gamma0_membership_iff_lower_left_div _ G).1 hG
  have h_ga_le_as : (G : Matrix (Fin 2) (Fin 2) ℤ) * A = A' := by
    apply Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective
    dsimp only
    rw [int_matrix_map_mul_compat, ← beta_le_a, ← prime_avoidance, Units.val_mul, mapGL_real_coe_eq_map_int_to_real]
  have h_det_bound_3 : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact G.det_coe
  have h_cube_div_zero : ∀ z : ℤ, (h : ℤ) ^ 3 * t ∣ z → ((z : ℤ) : ZMod h) = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_trans ⟨(h : ℤ) ^ 2 * t, by ring⟩ hz)
  have h_g_le_iterate := h_cube_div_zero _ h_continuous_on_2
  have a1_ne_zero := h_cube_div_zero _ hA.2.1
  have h_val_bound_6 : ((G 0 0 : ℤ) : ZMod h) = 1 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => ((M 0 0 : ℤ) : ZMod h)) h_ga_le_as
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    push_cast at e
    rw [hA.2.2.1, a1_ne_zero, hA'.2.2.1] at e
    simpa using e
  have hd_one_one : ((G 1 1 : ℤ) : ZMod h) = 1 := by
    have e := congrArg (Int.cast : ℤ → ZMod h) h_det_bound_3
    push_cast at e
    rw [h_val_bound_6, h_g_le_iterate] at e
    simpa using e
  have h_log_height_bound_7 : matrix_property_def h t 1 G := ⟨h_det_bound_3, h_continuous_on_2, h_val_bound_6, by push_cast; exact hd_one_one⟩
  obtain ⟨B, hB, -, hBe⟩ := combined_upper_lower_conjugation h t hh 1 1 r p (by simp) G h_log_height_bound_7
  rw [mul_one, mul_one] at hBe
  have c_pow_le_det : (B : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hB.1
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ (⟨B, c_pow_le_det⟩ : SL(2, ℤ)),
    Subgroup.mem_map.2 ⟨(⟨B, c_pow_le_det⟩ : SL(2, ℤ)),
      (gamma0_membership_iff_lower_left_div _ _).2 (by push_cast; exact hB.2.1), rfl⟩,
    ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hX]
  exact hBe

private lemma gamma0_surjective_mod_h (M h l' : ℕ) (hM : 1 ≤ M) (h_le_maximal : h ∣ M) (hcop : l'.Coprime h) :
    ∃ g ∈ Gamma0 M, ((g 0 0 : ℤ) : ZMod h) = l' := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨x, hx⟩ := ZMod.unitsMap_surjective h_le_maximal (ZMod.unitOfCoprime l' hcop)
  have block_sign_matrix : (M : ℤ) ∣ ((x : ZMod M).val : ℤ) * (((x⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  obtain ⟨b, hb⟩ := block_sign_matrix
  refine ⟨(⟨!![((x : ZMod M).val : ℤ), b; (M : ℤ), (((x⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ)],
    ?_⟩ : SL(2, ℤ)), (gamma0_membership_iff_lower_left_div _ _).2 (dvd_refl _), ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hb
  · change ((((x : ZMod M).val : ℤ)) : ZMod h) = l'
    have h1 : ((ZMod.unitsMap h_le_maximal x : (ZMod h)ˣ) : ZMod h) = (l' : ZMod h) := by
      rw [hx, ZMod.coe_unitOfCoprime]
    rw [ZMod.unitsMap_def, Units.coe_map] at h1
    change ZMod.cast (x : ZMod M) = (l' : ZMod h) at h1
    rw [ZMod.cast_eq_val] at h1
    exact_mod_cast h1

theorem hecke_eigenvalue_congruence_valuation_height_bounds_5_3 : hecke_eigenvalue_congruence_valuation_height_bounds_5_2 := by
  intro M h l l' hM h3 hl hlh hll'
  obtain ⟨t, rfl⟩ := h3
  have hh : h ≠ 0 := by rintro rfl; simp at hM
  have h_last_4 : h ^ 3 * t / h = h ^ 2 * t := by
    rw [show h ^ 3 * t = h * (h ^ 2 * t) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [h_last_4]
  have h_l_mul_unit : ((l * l' : ℕ) : ZMod h) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hll']; simp
  have hcop : l'.Coprime h := by
    rw [← ZMod.isUnit_iff_coprime]
    push_cast at h_l_mul_unit
    exact ⟨⟨_, _, by rw [mul_comm]; exact h_l_mul_unit, h_l_mul_unit⟩, rfl⟩
  obtain ⟨g, hg, hgl⟩ := gamma0_surjective_mod_h (h ^ 3 * t) h l' hM
    (dvd_mul_of_dvd_left (dvd_pow_self h (by norm_num)) t) hcop
  refine ⟨g, hg, fun F hF j k => ?_⟩
  set Γ : Subgroup (GL (Fin 2) ℝ) :=
    (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ) with hΓ
  have h_field : ∀ γ ∈ Γ, F ∣[(2 : ℤ)] γ = F := by
    intro γ hγ
    obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.1 hγ
    have := hF G hG
    rwa [ModularForm.SL_slash] at this
  have hee : (((l : ℤ) * (l' : ℤ) : ℤ) : ZMod h) = 1 := by push_cast; exact_mod_cast h_l_mul_unit
  set X : GL (Fin 2) ℝ :=
    upperRightHom ((h : ℝ)⁻¹) ^ j * (lower_unipotent_matrix_valuation_height_bounds_5_3 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ k with h_ratio_quantity_eq
  set X' : GL (Fin 2) ℝ := upperRightHom ((h : ℝ)⁻¹) ^ (j * l) *
    (lower_unipotent_matrix_valuation_height_bounds_5_3 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ (k * l') with hx'_def
  have hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = upper_unipotent_matrix_valuation_height_bounds_5_4 h j * lower_unipotent_matrix_valuation_height_bounds_5_4 h t k := by
    rw [h_ratio_quantity_eq, Units.val_mul, upperRightHom_pow_coe_eq, pow_coe_eq]
  have hX' : (X' : Matrix (Fin 2) (Fin 2) ℝ) =
      upper_unipotent_matrix_valuation_height_bounds_5_4 h ((j : ℤ) * l) * lower_unipotent_matrix_valuation_height_bounds_5_4 h t ((k : ℤ) * l') := by
    rw [hx'_def, Units.val_mul, upperRightHom_pow_coe_eq, pow_coe_eq]
    simp only [Nat.cast_mul]
  obtain ⟨h_remaining_cond, h_set_membership⟩ := double_coset_surjectivity h t l hh hl hlh l' j k hee X X' hX hX'
  have hnorm := existence_of_conjugating_gamma_in_gamma0 h t l hh j k X hX
  by_cases w_bound : l ∣ h ^ 3 * t
  · obtain ⟨π, hπ⟩ := equiv_permutation_existence Γ (target_set_valuation_height_bounds_5 h t l)
      (fun x : Fin l => real_GL_matrix_from_option h l g (some x)) X X'
      (fun x => in_target_set h t l l' hl h_l_mul_unit g hg hgl (some x) (by simp))
      (fun β hβ => by
        obtain ⟨o, ho, γ, hγ, he⟩ := target_set_elements_decompose h t l hl hlh g hg β hβ
        cases o with
        | none => exact absurd w_bound (ho rfl)
        | some x => exact ⟨x, γ, hγ, he⟩)
      (fun x y γ hγ he => Option.some_injective _ (option_index_unique h t l hl hlh g _ _ γ hγ he))
      h_remaining_cond h_set_membership hnorm
    have key := sum_slash_action_permutation Γ F h_field _ X X' π hπ
    simp only [hecke_operator_sum, w_bound, ↓reduceIte, add_zero, Finset.sum_range]
    exact key
  · obtain ⟨π, hπ⟩ := equiv_permutation_existence Γ (target_set_valuation_height_bounds_5 h t l) (real_GL_matrix_from_option h l g) X X'
      (fun o => in_target_set h t l l' hl h_l_mul_unit g hg hgl o (fun _ => w_bound))
      (fun β hβ => by
        obtain ⟨o, -, γ, hγ, he⟩ := target_set_elements_decompose h t l hl hlh g hg β hβ
        exact ⟨o, γ, hγ, he⟩)
      (fun o o' γ hγ he => option_index_unique h t l hl hlh g o o' γ hγ he)
      h_remaining_cond h_set_membership hnorm
    have key := sum_slash_action_permutation Γ F h_field _ X X' π hπ
    rw [Fintype.sum_option, Fintype.sum_option] at key
    simp only [hecke_operator_sum, w_bound, ↓reduceIte, Finset.sum_range]
    rw [add_comm, add_comm (∑ x : Fin l, _)]
    exact key

end valuation_height_bounds_4
