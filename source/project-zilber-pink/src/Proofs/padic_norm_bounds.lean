import Mathlib
import Proofs.idempotent_filtration_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex NumberField almost_complex_lattice_automorphic.lie_adjugation_intertwining
open frobenius_lift_framework (rule_entry map_int_to_rat)
open E (vector_field_and_frame_conditions submodule_extension_structure theta_linear_map)

section section_name_39
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_mul_le_mul_norm_e7_padic_matrix_and_dense_action {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : sq_matrix m ℚ_[l]} (hA : abs_val_le_pow a A) (hB : abs_val_le_pow b B) :
    abs_val_le_pow (a * b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem norm_add_le_common_bound {a : ℝ} {A B : sq_matrix m ℚ_[l]} (hA : abs_val_le_pow a A) (hB : abs_val_le_pow a B) : abs_val_le_pow a (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem norm_sum_le_sum_bound {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (f : ι → sq_matrix m ℚ_[l])
    (h : ∀ i ∈ s, abs_val_le_pow a (f i)) : abs_val_le_pow a (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun i hi => h i hi j k)

theorem norm_one_le_natural_coe (c : ℕ) : abs_val_le_pow 1 ((c : sq_matrix m ℚ_[l])) := by
  intro i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split_ifs
  · simpa using Padic.norm_int_le_one (p := l) (c : ℤ)
  · simp

theorem norm_one_le_pow {A : sq_matrix m ℚ_[l]} (hA : abs_val_le_pow 1 A) (k : ℕ) : abs_val_le_pow 1 (A ^ k) := by
  induction k with
  | zero => simpa using norm_one_le_natural_coe (l := l) (m := m) 1
  | succ k ih => rw [pow_succ]; simpa using norm_mul_le_mul_norm_e7_padic_matrix_and_dense_action zero_le_one zero_le_one ih hA

theorem idempotent_minus_unit_pow_bound {ε δ : sq_matrix m ℚ_[l]} {E : ℝ} (hE : 1 ≤ E) (hε : abs_val_le_pow E ε) (h_eps_sq_eq_one : ε * ε = ε)
    (hδ : abs_val_le_pow 1 δ) (hc : Commute ε δ) (N : ℕ) : abs_val_le_pow E ((ε - δ) ^ N) := by
  rw [sub_eq_add_neg, (hc.neg_right).add_pow]
  apply norm_sum_le_sum_bound _ (by linarith)
  intro k _
  have h1 : abs_val_le_pow 1 ((-δ) ^ (N - k)) := norm_one_le_pow (fun i j => by simpa using hδ i j) _
  have h2 : abs_val_le_pow 1 ((N.choose k : sq_matrix m ℚ_[l])) := norm_one_le_natural_coe _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    intro i j
    exact ((norm_mul_le_mul_norm_e7_padic_matrix_and_dense_action zero_le_one zero_le_one h1 h2) i j).trans (by simpa using hE)
  · rw [IsIdempotentElem.pow_eq h_eps_sq_eq_one hk.ne']
    have := norm_mul_le_mul_norm_e7_padic_matrix_and_dense_action (by linarith) zero_le_one (norm_mul_le_mul_norm_e7_padic_matrix_and_dense_action (by linarith) zero_le_one hε h1) h2
    simpa using this

theorem l_adic_approximation_by_rationals (c : ℚ_[l]) : ∃ (k s : ℕ), ‖c - (((k : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l])‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h_last_bound_4 : (0 : ℝ) < l := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hz : ‖(l : ℚ_[l]) ^ s * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  set z : ℤ_[l] := ⟨_, hz⟩ with z_def
  refine ⟨PadicInt.appr z s, s, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).mpr (PadicInt.appr_spec s z)
  rw [PadicInt.norm_def] at h
  have l_ne_one : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : c - (((PadicInt.appr z s : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l]) =
      ((z - (PadicInt.appr z s : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) / (l : ℚ_[l]) ^ s := by
    rw [PadicInt.coe_sub, z_def]
    push_cast
    field_simp
  rw [key, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  calc _ ≤ (l : ℝ) ^ (-(s : ℤ)) * (l : ℝ) ^ s := by gcongr
    _ = 1 := by rw [_root_.zpow_neg, _root_.zpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem l_adic_norm_implies_integrality (a : ℤ) (t e : ℕ) (h : ‖((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ e) :
    ∃ z : ℤ, (l : ℚ) ^ e * ((a : ℚ) / (l : ℚ) ^ t) = z := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rcases le_or_gt t e with hte | hte
  · refine ⟨a * (l : ℤ) ^ (e - t), ?_⟩
    push_cast
    rw [← Nat.sub_add_cancel hte, pow_add, Nat.add_sub_cancel]
    field_simp
  · have h2 : ‖((a : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((t - e : ℕ) : ℤ)) := by
      have hc : ((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l]) = (a : ℚ_[l]) / (l : ℚ_[l]) ^ t := by
        push_cast; ring
      rw [hc, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      have ht : (l : ℝ) ^ t = (l : ℝ) ^ (t - e) * (l : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hte.le]
      rw [ht] at h
      have hpos : (0 : ℝ) < (l : ℝ) ^ (t - e) := pow_pos hl _
      have h_pow_pos_3 : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl _
      rw [← one_div, le_div_iff₀ hpos]
      have h' : (‖(a : ℚ_[l])‖ * (l : ℝ) ^ (t - e)) * (l : ℝ) ^ e ≤ 1 * (l : ℝ) ^ e := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h' h_pow_pos_3
    obtain ⟨z, hz⟩ := (Padic.norm_int_le_pow_iff_dvd a (t - e)).mp h2
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← Nat.sub_add_cancel hte.le, pow_add, Nat.add_sub_cancel]
    field_simp

theorem map_mul_is_multiplicative_e7_padic_matrix_and_dense_action (A B : sq_matrix m ℚ) : (theta_linear_map (A * B) : sq_matrix m ℚ_[l]) = theta_linear_map A * theta_linear_map B := by
  ext i j
  simp [theta_linear_map, Matrix.mul_apply]

theorem map_add_is_additive (A B : sq_matrix m ℚ) : (theta_linear_map (A + B) : sq_matrix m ℚ_[l]) = theta_linear_map A + theta_linear_map B := by
  ext i j
  simp [theta_linear_map]

theorem map_smul_is_compatible (q : ℚ) (A : sq_matrix m ℚ) : (theta_linear_map (q • A) : sq_matrix m ℚ_[l]) = (q : ℚ_[l]) • theta_linear_map A := by
  ext i j
  simp [theta_linear_map]

theorem map_pow_is_multiplicative (A : sq_matrix m ℚ) (N : ℕ) : (theta_linear_map (A ^ N) : sq_matrix m ℚ_[l]) = theta_linear_map A ^ N := by
  induction N with
  | zero => ext i j; simp [theta_linear_map, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih => rw [pow_succ, map_mul_is_multiplicative_e7_padic_matrix_and_dense_action, ih, pow_succ]

theorem map_finset_sum_e7_padic_matrix_and_dense_action {ι : Type} (s : Finset ι) (f : ι → sq_matrix m ℚ) :
    (theta_linear_map (∑ i ∈ s, f i) : sq_matrix m ℚ_[l]) = ∑ i ∈ s, theta_linear_map (f i) := by
  ext i j
  simp [theta_linear_map, Matrix.sum_apply]

theorem map_int_to_l_adic_is_unit (A : sq_matrix m ℤ) : abs_val_le_pow 1 (theta_linear_map (map_int_to_rat A) : sq_matrix m ℚ_[l]) := by
  intro i j
  simpa [theta_linear_map, map_int_to_rat] using Padic.norm_int_le_one (p := l) (A i j)

end section_name_39

theorem idempotent_integrality_condition_holds : idempotent_integrality_condition := by
  intro F _ _ m ω l _ ε hO hε fiber_product_construction
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; exact i.elim0
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h_last_bound_4 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have main_implication_13 : ∀ a ∈ theta_linear_map (l := l) '' Set.range ω, ∀ b ∈ theta_linear_map (l := l) '' Set.range ω, Commute a b := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩ _ ⟨_, ⟨g, rfl⟩, rfl⟩
    show _ * _ = _ * _
    rw [← map_mul_is_multiplicative_e7_padic_matrix_and_dense_action, ← map_mul_is_multiplicative_e7_padic_matrix_and_dense_action, ← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ a ∈ Submodule.span ℚ_[l] (theta_linear_map (l := l) '' Set.range ω), ∀ q ∈ theta_linear_map (l := l) '' Set.range ω,
      Commute a q := by
    intro a ha q hq
    induction ha using Submodule.span_induction with
    | mem x hx => exact main_implication_13 x hx q hq
    | zero => exact Commute.zero_left q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have hmul : ∀ f : F, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * f) := by
    intro f
    have h1 : IsAlgebraic ℤ f :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic f)
    obtain ⟨d, hd, hi⟩ := IsAlgebraic.exists_integral_multiple h1
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  obtain ⟨r, c, g, hsum⟩ := Submodule.mem_span_set'.mp hε
  have hg : ∀ i, ∃ y : F, (theta_linear_map (ω y) : sq_matrix m ℚ_[l]) = (g i : sq_matrix m ℚ_[l]) := by
    intro i; obtain ⟨_, ⟨y, rfl⟩, h⟩ := (g i).2; exact ⟨y, h⟩
  choose f hf using hg
  choose d moller_character_formula hdi using fun i => hmul (f i)
  let b : Fin r → 𝓞 F := fun i => ⟨(d i : F) * f i, hdi i⟩
  have hbv : ∀ i, ((b i : 𝓞 F) : F) = (d i : F) * f i := fun i => rfl
  let c' : Fin r → ℚ_[l] := fun i => c i / (d i : ℚ_[l])
  have h_theta_linear_smul : ∀ (z : ℤ) (A : sq_matrix m ℚ), (theta_linear_map ((z : sq_matrix m ℚ) * A) : sq_matrix m ℚ_[l]) = (z : ℚ_[l]) • theta_linear_map A := by
    intro z A
    rw [show ((z : sq_matrix m ℚ) * A) = z • A by rw [zsmul_eq_mul]]
    ext i j
    simp only [theta_linear_map, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have theta_linear : ∀ (z : ℕ) (A : sq_matrix m ℚ), (theta_linear_map ((z : sq_matrix m ℚ) * A) : sq_matrix m ℚ_[l]) = (z : ℚ_[l]) • theta_linear_map A := by
    intro z A
    rw [show ((z : sq_matrix m ℚ) * A) = z • A by rw [nsmul_eq_mul]]
    ext i j
    simp only [theta_linear_map, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hε' : ε = ∑ i, c' i • (theta_linear_map (ω (b i)) : sq_matrix m ℚ_[l]) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (theta_linear_map (ω ((b i : 𝓞 F) : F)) : sq_matrix m ℚ_[l]) = (d i : ℚ_[l]) • (g i : sq_matrix m ℚ_[l]) := by
      rw [hbv, map_mul, map_intCast, h_theta_linear_smul, hf i]
    have hd : (d i : ℚ_[l]) ≠ 0 := by exact_mod_cast moller_character_formula i
    rw [h1, smul_smul]
    congr 1
    simp only [c']
    field_simp
  choose k s homomorphism_lift_via_surjection using fun i => l_adic_approximation_by_rationals (l := l) (c' i)
  let q : Fin r → ℚ := fun i => (k i : ℚ) / (l : ℚ) ^ s i
  let x : F := ∑ i, (q i : F) * (b i : F)
  let S : ℕ := ∑ i, s i
  have hsle : ∀ i, s i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  let y : 𝓞 F := ∑ i, ((k i * l ^ (S - s i) : ℕ) : 𝓞 F) * b i
  have hyx : ((y : 𝓞 F) : F) = ((l ^ S : ℕ) : F) * x := by
    simp only [y, x, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : (l : F) ^ S = (l : F) ^ (S - s i) * (l : F) ^ (s i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsle i)]
    have h_log_f : (l : F) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [q]
    push_cast
    rw [hS]
    field_simp
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖ε i j‖) l_ne_one
  have circle_integrable_2 : abs_val_le_pow ((l : ℝ) ^ e) ε := by
    intro i j
    refine le_trans ?_ he.le
    calc ‖ε i j‖ ≤ ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (ε i j)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖ε i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have he1 : (1 : ℝ) ≤ (l : ℝ) ^ e := one_le_pow₀ l_ne_one.le
  let Q : sq_matrix m ℚ_[l] := theta_linear_map (ω x)
  have h_sum_ne_zero_2 : Q = ∑ i, ((q i : ℚ) : ℚ_[l]) • (theta_linear_map (ω (b i)) : sq_matrix m ℚ_[l]) := by
    simp only [Q, x]
    rw [map_sum, map_finset_sum_e7_padic_matrix_and_dense_action]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_intro_128 : ω ((q i : ℚ) : F) = algebraMap ℚ (sq_matrix m ℚ) (q i) := by
      rw [← eq_ratCast (algebraMap ℚ F) (q i)]
      exact ω.toRatAlgHom.commutes (q i)
    rw [map_mul, h_intro_128, ← Algebra.smul_def, map_smul_is_compatible]
  let δ := ε - Q
  have delta_expansion : δ = ∑ i, (c' i - ((q i : ℚ) : ℚ_[l])) • (theta_linear_map (ω (b i)) : sq_matrix m ℚ_[l]) := by
    simp only [δ]
    rw [hε', h_sum_ne_zero_2, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have term_zjvzvo : abs_val_le_pow 1 δ := by
    rw [delta_expansion]
    apply norm_sum_le_sum_bound _ zero_le_one
    intro i _
    obtain ⟨A, hA⟩ := hO (b i)
    rw [hA]
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h2 := map_int_to_l_adic_is_unit (l := l) A u v
    calc _ ≤ 1 * 1 := mul_le_mul (homomorphism_lift_via_surjection i) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have eps_times_one_minus_eps_zero : Commute ε Q := hcomm ε hε Q ⟨ω x, ⟨x, rfl⟩, rfl⟩
  have hεδ : Commute ε δ := (Commute.refl ε).sub_right eps_times_one_minus_eps_zero
  have h_sign_map : ∀ N : ℕ, abs_val_le_pow ((l : ℝ) ^ e) (Q ^ N) := by
    intro N
    have hq_exists : Q = ε - δ := by simp only [δ]; abel
    rw [hq_exists]
    exact idempotent_minus_unit_pow_bound he1 circle_integrable_2 fiber_product_construction term_zjvzvo hεδ N
  have h_p_divides : ∀ N : ℕ, ∀ i j, ∃ z : ℤ, (l : ℚ) ^ e * ((ω x) ^ N) i j = z := by
    intro N i j
    obtain ⟨A, hA⟩ := hO (y ^ N)
    have hy' : ((y ^ N : 𝓞 F) : F) = ((l ^ (S * N) : ℕ) : F) * x ^ N := by
      have h0 : ((y ^ N : 𝓞 F) : F) = ((y : 𝓞 F) : F) ^ N := map_pow (algebraMap (𝓞 F) F) y N
      rw [h0, hyx, mul_pow]
      push_cast
      rw [pow_mul]
    have h1 : (map_int_to_rat A) i j = ((l ^ (S * N) : ℕ) : ℚ) * ((ω x) ^ N) i j := by
      rw [← hA, hy', map_mul, map_natCast, map_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : ((ω x) ^ N) i j = (A i j : ℚ) / (l : ℚ) ^ (S * N) := by
      rw [eq_div_iff (pow_ne_zero _ h_last_bound_4)]
      have h3 : (map_int_to_rat A) i j = (A i j : ℚ) := rfl
      rw [h3] at h1
      push_cast at h1
      rw [h1, mul_comm]
    have h4 := h_sign_map N i j
    simp only [Q] at h4
    rw [← map_pow_is_multiplicative] at h4
    have h5 : (theta_linear_map ((ω x) ^ N) : sq_matrix m ℚ_[l]) i j = ((((ω x) ^ N) i j : ℚ) : ℚ_[l]) := rfl
    rw [h5, h2] at h4
    obtain ⟨z, hz⟩ := l_adic_norm_implies_integrality (l := l) (A i j) (S * N) e h4
    exact ⟨z, by rw [h2]; exact hz⟩
  let φ : sq_matrix m ℤ →ₗ[ℤ] sq_matrix m ℚ :=
    (AddMonoidHom.mk' (fun B : sq_matrix m ℤ => ((l : ℚ) ^ e)⁻¹ • map_int_to_rat B) (by
      intro B C
      rw [← smul_add]
      congr 1
      ext i j
      simp [map_int_to_rat])).toIntLinearMap
  have house_pow_le_pow_house : ∀ N : ℕ, (ω x) ^ N ∈ LinearMap.range φ := by
    intro N
    choose z hz using h_p_divides N
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    have h_height_bound_28 : ((l : ℚ) ^ e) ≠ 0 := pow_ne_zero _ h_last_bound_4
    show ((l : ℚ) ^ e)⁻¹ * (z i j : ℚ) = _
    rw [← hz i j]
    field_simp
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  haveI : IsNoetherian ℤ (LinearMap.range φ) := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ω x} : Set (sq_matrix m ℚ))) ≤ LinearMap.range φ := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨N, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact house_pow_le_pow_house N
  have omega_integral : IsIntegral ℤ (ω x) :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) _ (Algebra.subset_adjoin rfl)
  have h_is_integral_7 : IsIntegral ℤ x := (isIntegral_algHom_iff ω.toIntAlgHom ω.injective).mp omega_integral
  obtain ⟨A, hA⟩ := hO ⟨x, h_is_integral_7⟩
  have hA' : ω x = map_int_to_rat A := hA
  have h_epsilon_eq : ε = Q + δ := by simp only [δ]; abel
  rw [h_epsilon_eq]
  have bounded_section_degree : Q = theta_linear_map (map_int_to_rat A) := by simp only [Q]; rw [hA']
  rw [bounded_section_degree]
  exact norm_add_le_common_bound (map_int_to_l_adic_is_unit A) term_zjvzvo

end almost_complex_lattice_automorphic.E7
