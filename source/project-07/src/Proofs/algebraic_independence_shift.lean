module
public import Proofs.diophantine_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open Polynomial Real bounded_height_framework.V.algebraic_independence_bounding

private theorem monotone_bound_transfer_diophantine_counting_height_bounds {G K : ℕ → ℕ} {n : ℕ} {J : ℝ} {ι : Type} {T : Finset (ι → ℤ)} (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hK : G n ≤ K n) (h : cardinality_bound_or_parametrization G n J T) : cardinality_bound_or_parametrization K n J T := by
  have hK' : (G n : ℝ) ≤ K n := by exact_mod_cast hK
  rcases h with h | ⟨p, T', hT', hc, hd, hs⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hK' (exp_pos _).le))
  · refine Or.inr ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hK), fun i => (hd i).trans hK, fun x hx => ?_⟩
    obtain ⟨s, hs₁, hs₂⟩ := hs x hx
    exact ⟨s, hs₁.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right hK' left_kernel_of_one_minus_eps)), hs₂⟩

private theorem exists_algebraically_independent_pair : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (a b : Ω),
    AlgebraicIndependent ℚ ![a, b] := by
  let K := FractionRing (MvPolynomial (Fin 2) ℚ)
  let Ω := AlgebraicClosure K
  let ψ : MvPolynomial (Fin 2) ℚ →+* Ω := (algebraMap K Ω).comp (algebraMap (MvPolynomial (Fin 2) ℚ) K)
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Ω := MvPolynomial.aeval fun i => ψ (MvPolynomial.X i)
  have hψ : Function.Injective ψ := (algebraMap K Ω).injective.comp (IsFractionRing.injective _ K)
  have he : φ.toRingHom = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (Subsingleton.elim (φ.toRingHom.comp MvPolynomial.C) (ψ.comp MvPolynomial.C)) r
    · simp [φ]
  have hφ : Function.Injective φ := fun x y h => hψ (by rw [← he]; exact h)
  have hX := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map' hφ
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), ?_⟩
  convert hX using 1
  funext i; fin_cases i <;> rfl

private theorem existence_nonvanishing_mod_p {k : ℕ} {I : Set (MvPolynomial (Fin (k + 2)) ℤ)} (hI : degenerate_or_pell_form I) : ∃ f ∈ I, f ≠ 0 := by
  by_contra! kernel_nonzero
  obtain ⟨Ω, _, _, _, a, b, hab⟩ := exists_algebraically_independent_pair
  let u : Fin (k + 2) → Ω := Fin.cons a fun _ => b
  exact hI Ω u (fun f hf => by rw [kernel_nonzero f hf, map_zero]) a (Algebra.subset_adjoin ⟨0, rfl⟩) b
    (Algebra.subset_adjoin ⟨Fin.succ 0, rfl⟩) hab

private theorem ideal_transfer_via_linear_substitution {m : ℕ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} {I' : Set (MvPolynomial (Fin m) ℤ)}
    (c : Fin m → ℕ) (hI : degenerate_or_pell_form I) (hlift : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω), IsAlgClosed Ω →
      common_zero_of_integer_set I' u → ∃ t, common_zero_of_integer_set I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) : degenerate_or_pell_form I' := by
  intro Ω _ _ _ u hu a ha b hb
  obtain ⟨t, ht⟩ := hlift Ω u inferInstance hu
  have hle : Algebra.adjoin ℚ (Set.range u) ≤
      Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) := by
    refine Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_)
    have h₁ : u i + c i * t ∈ Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) :=
      Algebra.subset_adjoin ⟨i.succ, by simp⟩
    have h₀ : t ∈ Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) :=
      Algebra.subset_adjoin ⟨0, by simp⟩
    have hu : u i = (u i + c i * t) - c i * t := by ring
    rw [hu]
    exact Subalgebra.sub_mem _ h₁ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) h₀)
  exact hI Ω _ ht a (hle ha) b (hle hb)

private theorem aeval_coe_int_to_field {σ Ω : Type} [Field Ω] [CharZero Ω] (x : σ → ℤ) (f : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (fun i => (x i : Ω)) f = (MvPolynomial.aeval x f : Ω) := by
  have h := MvPolynomial.aeval_algebraMap_apply Ω x f
  simpa [Function.comp_def] using h

private def eval_succ_poly {m : ℕ} (c : Fin m → ℕ) (x : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i => x i.succ - c i * x 0

private theorem shifted_difference_injective {m : ℕ} (c : Fin m → ℕ) {x y : Fin (m + 1) → ℤ} (h : eval_succ_poly c x = eval_succ_poly c y)
    (h₀ : x 0 = y 0) : x = y := by
  funext i
  refine Fin.cases h₀ (fun j => ?_) i
  have hj := congr_fun h j
  simp only [eval_succ_poly, h₀] at hj
  linarith

private theorem shifted_difference_roundtrip {m : ℕ} (c : Fin m → ℕ) (x : Fin (m + 1) → ℤ) :
    (Fin.cons (x 0 : ℚ) fun i => ((eval_succ_poly c x i : ℤ) : ℚ) + (c i : ℚ) * (x 0 : ℚ) : Fin (m + 1) → ℚ) =
      fun i => (x i : ℚ) := by
  funext i
  refine Fin.cases (by simp) (fun j => ?_) i
  simp [eval_succ_poly]

private theorem card_bound_via_shifted_difference {m n : ℕ} (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ) (ha : a ≠ 0)
    (hF : F.leadingCoeff = MvPolynomial.C a) (hn : F.natDegree ≤ n) (T : Finset (Fin (m + 1) → ℤ))
    (hT : ∀ x ∈ T, F.eval₂ (MvPolynomial.aeval fun i => ((eval_succ_poly c x i : ℤ) : ℚ)).toRingHom (x 0 : ℚ) = 0) :
    T.card ≤ n * (T.image (eval_succ_poly c)).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ fun u _ => ?_
  let φ : MvPolynomial (Fin m) ℤ →+* ℚ := (MvPolynomial.aeval fun i => (u i : ℚ)).toRingHom
  have hlc : φ F.leadingCoeff ≠ 0 := by simp [φ, hF, ha]
  have hQ : F.map φ ≠ 0 := by
    intro h
    have hl := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc
    rw [h, leadingCoeff_zero] at hl
    exact hlc hl.symm
  have hinj : Set.InjOn (fun x : Fin (m + 1) → ℤ => (x 0 : ℚ)) ({x ∈ T | eval_succ_poly c x = u} : Finset _) := by
    intro x hx y hy hxy
    exact shifted_difference_injective c ((Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.symm)
      (Int.cast_injective hxy)
  rw [← Finset.card_image_of_injOn hinj]
  refine (card_le_degree_of_subset_roots fun r hr => ?_).trans
    ((natDegree_map_of_leadingCoeff_ne_zero φ hlc).le.trans hn)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨h_prod_ne_zero, hxu⟩ := Finset.mem_filter.1 hx
  rw [mem_roots hQ, IsRoot, eval_map]
  have h := hT x h_prod_ne_zero
  rw [hxu] at h
  exact h

private theorem aeval_degree_bound_aeval_degree_and_lift_bounds {m D : ℕ} (p : Fin m → ℚ[X]) (hp : ∀ i, (p i).natDegree ≤ D)
    (f : MvPolynomial (Fin m) ℤ) : (MvPolynomial.aeval p f).natDegree ≤ f.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (natDegree_mul_le).trans ?_
  rw [show (algebraMap ℤ ℚ[X] (f.coeff d)).natDegree = 0 by simp, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ d.support, (p i ^ d i).natDegree ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
    _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ f.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)

private theorem eval_eval_mul_const {m : ℕ} (F : (MvPolynomial (Fin m) ℤ)[X]) (p : Fin m → ℚ[X]) (b s t : ℚ) :
    (F.map (MvPolynomial.aeval p).toRingHom * C (C b)).evalEval s t =
      F.eval₂ (MvPolynomial.aeval fun i => (p i).eval s).toRingHom t * b := by
  have hφ : (evalRingHom s).comp (MvPolynomial.aeval p).toRingHom =
      (MvPolynomial.aeval fun i => (p i).eval s).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  simp only [evalEval, eval_mul, eval_C, eval_map]
  rw [← coe_evalRingHom, hom_eval₂, hφ]
  simp

private theorem exp_linear_bound_diophantine_counting_height_bounds {n : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) : ((n : ℝ) + 1) * exp J ≤ exp (((n : ℝ) + 2) * J) := by
  have h₁ : (n : ℝ) + 1 ≤ exp (((n : ℝ) + 1) * J) := by
    have := add_one_le_exp (((n : ℝ) + 1) * J)
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  calc ((n : ℝ) + 1) * exp J ≤ exp (((n : ℝ) + 1) * J) * exp J := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
    _ = exp (((n : ℝ) + 2) * J) := by rw [← exp_add]; ring_nf

private theorem main_height_bound_diophantine_counting_height_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (elim : coefficient_degree_bounds G) (half_module : factor_degree_growth_bounds G) (k : ℕ) :
    ∀ (n : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (k + 1)) ℤ)) (T : Finset (Fin (k + 1) → ℤ)), k ≤ n → 1 ≤ J →
      0 ≤ h → (∀ f ∈ I, basis_structure n h f) → degenerate_or_pell_form I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ common_zero_of_integer_set I x) →
        cardinality_bound_or_parametrization G^[6 * k + 1] n J T := by
  induction k with
  | zero =>
    intro n J h I T _ left_kernel_of_one_minus_eps _ _ _ hT
    have h₁ : 1 ≤ G^[6 * 0 + 1] n := le_trans (by omega) (hG.frame_growth_lower_bound n)
    refine Or.inr ⟨fun _ => X, T, subset_rfl, Nat.le_mul_of_pos_left _ h₁, fun _ => by rw [natDegree_X]; exact h₁,
      fun x hx => ⟨x 0, ?_, fun i => ?_⟩⟩
    · exact ((hT x hx).1 0).trans (exp_le_exp.2 (le_mul_of_one_le_left (by linarith) (by exact_mod_cast h₁)))
    · rw [show i = 0 from Fin.ext (by have := i.isLt; omega), eval_X]
  | succ k ih =>
    intro n J h I T hk left_kernel_of_one_minus_eps hh log_height_upper_bound_height_bounds_and_monotonicity volume_real_thin_eq hT
    rw [show 6 * (k + 1) + 1 = 6 * k + 7 by ring]
    obtain ⟨c, F, a, I', hc, ha, hlc, h_approx_5, h_elim_result, h_19, hE⟩ := elim n (k + 1) h I hk hh log_height_upper_bound_height_bounds_and_monotonicity (existence_nonvanishing_mod_p volume_real_thin_eq)
    have h_approximation_2 : degenerate_or_pell_form I' := ideal_transfer_via_linear_substitution c volume_real_thin_eq fun Ω _ _ u => (hE Ω u).2
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x ∈ T, common_zero_of_integer_set I' (eval_succ_poly c x) ∧
        F.eval₂ (MvPolynomial.aeval fun i => ((eval_succ_poly c x i : ℤ) : ℚ)).toRingHom (x 0 : ℚ) = 0 := by
      intro x hx
      have hI : common_zero_of_integer_set I (Fin.cons (x 0 : ℚ) fun i => ((eval_succ_poly c x i : ℤ) : ℚ) + (c i : ℚ) * (x 0 : ℚ) :
          Fin (k + 2) → ℚ) := by
        rw [shifted_difference_roundtrip]
        intro f hf
        rw [aeval_coe_int_to_field, (hT x hx).2 f hf, Int.cast_zero]
      obtain ⟨h₁, h₂⟩ := (hE ℚ fun i => ((eval_succ_poly c x i : ℤ) : ℚ)).1 _ hI
      refine ⟨fun f hf => ?_, h₂⟩
      have h₃ := h₁ f hf
      rw [aeval_coe_int_to_field] at h₃
      exact_mod_cast h₃
    have hT₁ : ∀ u ∈ T.image (eval_succ_poly c), (∀ i, |(u i : ℝ)| ≤ exp (((n : ℝ) + 2) * J)) ∧ common_zero_of_integer_set I' u := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨fun i => ?_, (house_zero_eq_zero_house_function_and_theta_polynomials x hx).1⟩
      have hb := (hT x hx).1
      have hci : (c i : ℝ) ≤ n := by exact_mod_cast hc i
      calc |((eval_succ_poly c x i : ℤ) : ℝ)| ≤ |(x i.succ : ℝ)| + (c i : ℝ) * |(x 0 : ℝ)| := by
            simp only [eval_succ_poly, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, Nat.abs_cast]
        _ ≤ exp J + n * exp J := add_le_add (hb _) (mul_le_mul hci (hb 0) (abs_nonneg _) n.cast_nonneg)
        _ = ((n : ℝ) + 1) * exp J := by ring
        _ ≤ exp (((n : ℝ) + 2) * J) := exp_linear_bound_diophantine_counting_height_bounds left_kernel_of_one_minus_eps
    have h_destruct : T.card ≤ n * (T.image (eval_succ_poly c)).card :=
      card_bound_via_shifted_difference c F a ha hlc h_approx_5 T fun x hx => (house_zero_eq_zero_house_function_and_theta_polynomials x hx).2
    have hJ' : 1 ≤ ((n : ℝ) + 2) * J := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have IH := ih (G n) (((n : ℝ) + 2) * J) (G n * (1 + h)) I' (T.image (eval_succ_poly c))
      (by have := hG.lower_tail_sup n; omega) hJ' (by positivity) h_19 h_approximation_2 hT₁
    set v := G^[6 * k + 1] (G n)
    set N := (n + 2) ^ 2 * v with hN
    have b₀ : n + 2 ≤ G^[6 * k + 2] n := hG.up (i := 1) (hG.frame_growth_lower_bound n) (by omega)
    have b₁ : v ≤ G^[6 * k + 2] n := le_rfl
    have ball_norm_equivalence : n ≤ G^[6 * k + 2] n := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg _ _
    have b₂ : (n + 2) ^ 2 ≤ G^[6 * k + 3] n := by rw [sq]; exact hG.entropy_subadditive b₀ b₀
    have b₃ : N ≤ G^[6 * k + 4] n := hG.entropy_subadditive b₂ (hG.up b₁ (by omega))
    have b₄ : G N ≤ G^[6 * k + 5] n := hG.iterate_bound_apply_g b₃
    have h_b3_prop : v * G N ≤ G^[6 * k + 6] n := hG.entropy_subadditive (hG.up b₁ (by omega)) b₄
    have b₆ : n * v * G N ≤ G^[6 * k + 7] n := by
      rw [mul_assoc]; exact hG.entropy_subadditive (hG.up ball_norm_equivalence (by omega)) h_b3_prop
    have h_b6 : G N * v * (n + 2) ≤ G^[6 * k + 7] n := by
      rw [mul_comm (G N) v]; exact hG.entropy_subadditive h_b3_prop (hG.up b₀ (by omega))
    have b₈ : v * G N + G N ≤ G^[6 * k + 7] n := hG.c_plus_8_le_C h_b3_prop (hG.up b₄ (by omega))
    have obtain_component_3 : n * v ≤ G^[6 * k + 7] n := hG.up (hG.entropy_subadditive ball_norm_equivalence b₁) (by omega)
    have hv₁ : 1 ≤ v := le_trans (by omega) b₀
    have hnN : n * v ≤ N := Nat.mul_le_mul_right _ (by nlinarith)
    rcases IH with h_card_avoidance | ⟨p', T₁', hsub, h_antidiag_card_bound, h_deriv_degree_le, h_matching⟩
    · left
      have h_gap_strict : (n + 2) * (n + 1) ≤ G n :=
        calc (n + 2) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
          _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ G n := hG.2 n
      have h_poly_bound_2 : ((n : ℝ) + 2) * (n + 1) ≤ G n := by exact_mod_cast h_gap_strict
      have exp_nilpotent_intertiner : ((n : ℝ) + 2) * J / ((G n : ℝ) + 1) ≤ J / (n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (T.card : ℝ) ≤ n * (T.image (eval_succ_poly c)).card := by exact_mod_cast h_destruct
        _ ≤ n * (v * exp (((n : ℝ) + 2) * J / ((G n : ℝ) + 1))) := mul_le_mul_of_nonneg_left h_card_avoidance n.cast_nonneg
        _ ≤ n * (v * exp (J / (n + 1))) := by gcongr
        _ = ((n * v : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
        _ ≤ G^[6 * k + 7] n * exp (J / (n + 1)) := by gcongr
    · choose! sf approximation_bound_transfer using h_matching
      classical
      set J₂ : ℝ := v * (((n : ℝ) + 2) * J) with h_compat_3
      let T₂ := T.filter fun x => eval_succ_poly c x ∈ T₁'
      let emb : (Fin (k + 2) → ℤ) → Fin 2 → ℤ := fun x => ![sf (eval_succ_poly c x), x 0]
      have h_next_component : Set.InjOn emb T₂ := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        have h₀ : sf (eval_succ_poly c x) = sf (eval_succ_poly c y) := congr_fun hxy 0
        have h₁ : x 0 = y 0 := congr_fun hxy 1
        refine shifted_difference_injective c (funext fun i => ?_) h₁
        have hi : ((eval_succ_poly c x i : ℤ) : ℚ) = ((eval_succ_poly c y i : ℤ) : ℚ) :=
          calc ((eval_succ_poly c x i : ℤ) : ℚ) = (p' i).eval (sf (eval_succ_poly c x) : ℚ) := ((approximation_bound_transfer _ hx').2 i).symm
            _ = (p' i).eval (sf (eval_succ_poly c y) : ℚ) := by rw [h₀]
            _ = _ := (approximation_bound_transfer _ hy').2 i
        exact_mod_cast hi
      have card_sum_bound_2 : T₁'.card ≤ T₂.card := by
        refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_image_le (s := T₂) (f := eval_succ_poly c))
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsub hu)
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hu⟩, rfl⟩
      have h_image_card : (T₂.image emb).card = T₂.card := Finset.card_image_of_injOn h_next_component
      have finrank_eq_card_x : T.card ≤ n * v * (T₂.image emb).card :=
        calc T.card ≤ n * (T.image (eval_succ_poly c)).card := h_destruct
          _ ≤ n * (v * T₁'.card) := Nat.mul_le_mul_left _ h_antidiag_card_bound
          _ ≤ n * (v * (T₂.image emb).card) := by rw [h_image_card]; gcongr
          _ = n * v * (T₂.image emb).card := by ring
      let φ : MvPolynomial (Fin (k + 1)) ℤ →+* ℚ[X] := (MvPolynomial.aeval p').toRingHom
      have hφa : φ (MvPolynomial.C a) = C (a : ℚ) := by simp [φ]
      have h_leading_coeff_ne_zero : φ F.leadingCoeff ≠ 0 := by rw [hlc, hφa]; simp [ha]
      have hmonic : (F.map φ * C (C ((a : ℚ)⁻¹))).Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_leadingCoeff_ne_zero φ h_leading_coeff_ne_zero, hlc, hφa,
          ← C_mul, mul_inv_cancel₀ (by exact_mod_cast ha), C_1]
      have total_coeff_degree_inst : valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial (F.map φ * C (C ((a : ℚ)⁻¹))) N := by
        refine ⟨?_, fun j => ?_⟩
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact natDegree_map_le.trans (h_approx_5.trans (le_trans (Nat.le_mul_of_pos_right _ hv₁) hnN))
        · rw [coeff_mul_C, coeff_map]
          refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact (aeval_degree_bound_aeval_degree_and_lift_bounds p' h_deriv_degree_le (F.coeff j)).trans
            ((Nat.mul_le_mul_right _ (h_elim_result j).1).trans hnN)
      have h_j_le_j2 : J ≤ J₂ := by
        have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv₁
        rw [h_compat_3]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have h_finite_submodule_base : bounded_height_rational_points (F.map φ * C (C ((a : ℚ)⁻¹))) J₂ (T₂.image emb) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨h_prod_ne_zero, hxs⟩ := Finset.mem_filter.1 hx
        refine ⟨Fin.forall_fin_two.2 ⟨(approximation_bound_transfer _ hxs).1, ((hT x h_prod_ne_zero).1 0).trans (exp_le_exp.2 h_j_le_j2)⟩, ?_⟩
        show (F.map (MvPolynomial.aeval p').toRingHom * C (C ((a : ℚ)⁻¹))).evalEval (sf (eval_succ_poly c x) : ℚ)
          (x 0 : ℚ) = 0
        rw [eval_eval_mul_const, show (fun i => (p' i).eval (sf (eval_succ_poly c x) : ℚ)) = fun i => ((eval_succ_poly c x i : ℤ) : ℚ)
          from funext (approximation_bound_transfer _ hxs).2, (house_zero_eq_zero_house_function_and_theta_polynomials x h_prod_ne_zero).2, zero_mul]
      rcases half_module N J₂ _ _ (left_kernel_of_one_minus_eps.trans h_j_le_j2) hmonic total_coeff_degree_inst h_finite_submodule_base with h_mmf_case | ⟨q, q_witness, h_coprime, pair_component, h_q_prop, q_exists_2⟩
      · left
        have exp_nilpotent_intertiner : J₂ / ((N : ℝ) + 1) ≤ J / (n + 1) := by
          have hN' : (N : ℝ) = ((n : ℝ) + 2) ^ 2 * v := by rw [hN]; push_cast; ring
          rw [div_le_div_iff₀ (by positivity) (by positivity), hN', h_compat_3]
          have : 0 ≤ J * v * ((n : ℝ) + 2) := by positivity
          nlinarith
        calc (T.card : ℝ) ≤ ((n * v : ℕ) : ℝ) * (T₂.image emb).card := by exact_mod_cast finrank_eq_card_x
          _ ≤ ((n * v : ℕ) : ℝ) * (G N * exp (J₂ / (N + 1))) := by gcongr
          _ ≤ ((n * v : ℕ) : ℝ) * (G N * exp (J / (n + 1))) := by gcongr
          _ = ((n * v * G N : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
          _ ≤ G^[6 * k + 7] n * exp (J / (n + 1)) := by gcongr
      · right
        choose! zeta_norm_bounds hrf using q_exists_2
        let h_rho_bound_2 := T₂.filter fun x => emb x ∈ q_witness
        let p : Fin (k + 2) → ℚ[X] := Fin.cons (q 1) fun i => (p' i).comp (q 0) + C (c i : ℚ) * q 1
        refine ⟨p, h_rho_bound_2, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, fun i => ?_, fun x hx => ?_⟩
        · have h₄ : q_witness.card ≤ h_rho_bound_2.card := by
            refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_image_le (s := h_rho_bound_2) (f := emb))
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h_coprime hz)
            exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hz⟩, rfl⟩
          calc T.card ≤ n * v * (T₂.image emb).card := finrank_eq_card_x
            _ ≤ n * v * (G N * q_witness.card) := Nat.mul_le_mul_left _ pair_component
            _ ≤ n * v * (G N * h_rho_bound_2.card) := by gcongr
            _ = n * v * G N * h_rho_bound_2.card := by ring
            _ ≤ G^[6 * k + 7] n * h_rho_bound_2.card := Nat.mul_le_mul_right _ b₆
        · refine Fin.cases ((h_q_prop 1).trans (hG.up b₄ (by omega))) (fun i => ?_) i
          show ((p' i).comp (q 0) + C (c i : ℚ) * q 1).natDegree ≤ _
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_comp_le.trans ((Nat.mul_le_mul (h_deriv_degree_le i) (h_q_prop 0)).trans
              (le_trans (Nat.le_add_right _ _) b₈))
          · exact (natDegree_C_mul_le _ _).trans ((h_q_prop 1).trans (le_trans (Nat.le_add_left _ _) b₈))
        · obtain ⟨hx₂, hxq⟩ := Finset.mem_filter.1 hx
          obtain ⟨h_prod_ne_zero, hxs⟩ := Finset.mem_filter.1 hx₂
          obtain ⟨hr₁, hr₂⟩ := hrf _ hxq
          refine ⟨zeta_norm_bounds (emb x), hr₁.trans (exp_le_exp.2 ?_), fun i => ?_⟩
          · have hb : ((G N * v * (n + 2) : ℕ) : ℝ) ≤ G^[6 * k + 7] n := by exact_mod_cast h_b6
            calc (G N : ℝ) * J₂ = ((G N * v * (n + 2) : ℕ) : ℝ) * J := by rw [h_compat_3]; push_cast; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
          · have h₀ : (q 0).eval (zeta_norm_bounds (emb x) : ℚ) = (sf (eval_succ_poly c x) : ℚ) := hr₂ 0
            have h₁ : (q 1).eval (zeta_norm_bounds (emb x) : ℚ) = (x 0 : ℚ) := hr₂ 1
            refine Fin.cases h₁ (fun j => ?_) i
            simp only [p, Fin.cons_succ, eval_add, eval_comp, eval_mul, eval_C, h₀, h₁, (approximation_bound_transfer _ hxs).2 j]
            simp [eval_succ_poly]

theorem height_bound_transfer_diophantine_counting_height_bounds (G G' : ℕ → ℕ) (hG : bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G') (elim : coefficient_degree_bounds G) (half_module : factor_degree_growth_bounds G) :
    multivariate_cardinality_bound G' := by
  intro n m J h I T hm left_kernel_of_one_minus_eps hh log_height_upper_bound_height_bounds_and_monotonicity volume_real_thin_eq hT
  refine monotone_bound_transfer_diophantine_counting_height_bounds (by linarith) ?_ (main_height_bound_diophantine_counting_height_bounds hG.1 elim half_module m n J h I T hm left_kernel_of_one_minus_eps hh log_height_upper_bound_height_bounds_and_monotonicity volume_real_thin_eq hT)
  have h₁ : 6 * m + 1 ≤ G^[99] n := by
    have h₂ : (n + 2) ^ 2 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₃ := hG.1.2 n
    have h₄ : G n ≤ G^[99] n := hG.1.up (i := 1) le_rfl (by omega)
    have h₅ : 6 * m + 1 ≤ (n + 2) ^ 2 := by nlinarith [two_mul_le_add_sq n 1]
    omega
  exact (hG.1.iterate_monotone_in_exponent_height_bounds_transfer h₁ le_rfl).trans (hG.2 n)

end valuation_height_bounds_4.diophantine_counting_height_bounds
