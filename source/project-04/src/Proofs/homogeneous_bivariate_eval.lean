import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework
namespace M
open Polynomial height_comparison_framework.compatible_valuation_family_structure
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem mono_sign_zero_exponent (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem mono_exponent_pair_one (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem homogeneous_decomp {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    F = ∑ k : Fin (de + 1), MvPolynomial.monomial (mono de k) (F.coeff (mono de k)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 = de
  · have hk : m 0 < de + 1 := by omega
    rw [Finset.sum_eq_single ⟨m 0, hk⟩]
    · have : mono de (m 0) = m := by
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (by simpa using congrArg (fun d => d 0) h))
    · simp
  · rw [hF.coeff_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      apply hm
      subst h
      have := b.isLt
      simp
      omega
    · rw [Finsupp.degree_eq_sum]; simpa [Fin.sum_univ_two] using hm

theorem eval₂_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (v : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ v F =
      ∑ k : Fin (de + 1), φ (F.coeff (mono de k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  conv_lhs => rw [homogeneous_decomp hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem eval_homogeneous (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval v F =
      ∑ k : Fin (de + 1), F.coeff (mono de k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) :=
  eval₂_eq (RingHom.id K) v hF

theorem eval₂_smul {L : Type*} [CommSemiring L] (φ : K →+* L) (c : L) (w : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ (c • w) F = c ^ de * MvPolynomial.eval₂ φ w F := by
  rw [eval₂_eq φ _ hF, eval₂_eq φ _ hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) + (de - k) = de := Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  have hc : c ^ de = c ^ (k : ℕ) * c ^ (de - k) := by rw [← pow_add, hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ring

theorem eval2_at_one_zero {L : Type*} [CommSemiring L] (φ : K →+* L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ ![1, 0] F = φ (F.coeff (mono de de)) := by
  rw [eval₂_eq φ _ hF, Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have hb' : de - (b : ℕ) ≠ 0 := by
      have := b.isLt
      have : (b : ℕ) ≠ de := fun h => hb (Fin.ext (by simpa using h))
      omega
    simp [zero_pow hb']
  · simp

theorem to_univariate_sum {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    regular_add_scalar F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [regular_add_scalar, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem to_univariate_coeff_diophantine_approximation_main_2 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (regular_add_scalar F).coeff k = F.coeff (mono de k) := by
  rw [to_univariate_sum hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem to_univariate_coeff_degree {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (regular_add_scalar F).coeff de = F.coeff (mono de de) := by
  simpa using to_univariate_coeff_diophantine_approximation_main_2 hF (Fin.last de)

theorem to_univariate_nat_degree_le {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (regular_add_scalar F).natDegree ≤ de := by
  rw [to_univariate_sum hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem to_univariate_eval2_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (regular_add_scalar F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [to_univariate_sum hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem to_univariate_eval_eq (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (regular_add_scalar F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, to_univariate_eval2_eq (RingHom.id K) t hF]
  rfl

theorem vec_t_one_ne_zero (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem to_univariate_is_coprime (f : coprime_homogeneous_pair K de) : IsCoprime (regular_add_scalar f.F) (regular_add_scalar f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (regular_add_scalar f.F) (regular_add_scalar f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, to_univariate_eval2_eq _ _ f.is_homogeneous_3, to_univariate_eval2_eq _ _ f.is_homogeneous_2,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.lie_module_property _ (vec_t_one_ne_zero a)

theorem leading_coeff_pair_nonzero_diophantine_approximation_main_2 (f : coprime_homogeneous_pair K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.lie_module_property ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval2_at_one_zero _ f.is_homogeneous_3,
    eval2_at_one_zero _ f.is_homogeneous_2] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem eval_pair_nonzero (f : coprime_homogeneous_pair K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (fatou_component : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have cons_le_sum_pairs : v 0 ≠ 0 := by
      intro h0; apply fatou_component; funext i; fin_cases i <;> simp [h0, hv1]
    have h_mul_self_sqrt : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [h_mul_self_sqrt, eval₂_smul φ _ _ f.is_homogeneous_3, eval2_at_one_zero φ f.is_homogeneous_3] at h1
    rw [h_mul_self_sqrt, eval₂_smul φ _ _ f.is_homogeneous_2, eval2_at_one_zero φ f.is_homogeneous_2] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ cons_le_sum_pairs
    rcases leading_coeff_pair_nonzero_diophantine_approximation_main_2 f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have h_mul_self_sqrt : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [h_mul_self_sqrt, eval₂_smul φ _ _ f.is_homogeneous_3, ← to_univariate_eval2_eq φ _ f.is_homogeneous_3] at h1
    rw [h_mul_self_sqrt, eval₂_smul φ _ _ f.is_homogeneous_2, ← to_univariate_eval2_eq φ _ f.is_homogeneous_2] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (regular_add_scalar f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (regular_add_scalar f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := to_univariate_is_coprime f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem mulVec_apply_x (f : coprime_homogeneous_pair K de) (v : Fin 2 → K) (i : Fin 2) :
    f.base_tag_true v i = ∑ k : Fin (de + 1),
      coefficient_matrix_height_comparison_framework de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := eval_homogeneous v f.is_homogeneous_3
  have h1 := eval_homogeneous v f.is_homogeneous_2
  fin_cases i
  · simpa [coprime_homogeneous_pair.base_tag_true, coefficient_matrix_height_comparison_framework, mono] using h0
  · simpa [coprime_homogeneous_pair.base_tag_true, coefficient_matrix_height_comparison_framework, mono] using h1

theorem mulVec_one_x (f : coprime_homogeneous_pair K de) (x : K) :
    f.base_tag_true ![x, 1] = ![(regular_add_scalar f.F).eval x, (regular_add_scalar f.G).eval x] := by
  funext i
  fin_cases i <;> simp [coprime_homogeneous_pair.base_tag_true, to_univariate_eval_eq x f.is_homogeneous_3, to_univariate_eval_eq x f.is_homogeneous_2]

theorem eval_pair_smul (f : coprime_homogeneous_pair K de) (c : K) (v : Fin 2 → K) :
    f.base_tag_true (c • v) = c ^ de • f.base_tag_true v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [coprime_homogeneous_pair.base_tag_true, hs _ f.is_homogeneous_3, hs _ f.is_homogeneous_2]

theorem eval_pair_nonvanishing (f : coprime_homogeneous_pair K de) (v : Fin 2 → K) (fatou_component : v ≠ 0) : f.base_tag_true v ≠ 0 := by
  intro h
  rcases eval_pair_nonzero f (RingHom.id K) v fatou_component with h' | h'
  · exact h' (by simpa [coprime_homogeneous_pair.base_tag_true] using congrFun h 0)
  · exact h' (by simpa [coprime_homogeneous_pair.base_tag_true] using congrFun h 1)

theorem some_property_instance_fraction_ring : compatible_valuation_family_structure.galois_analytic_division_framework := by
  intro K _ de f
  refine ⟨to_univariate_nat_degree_le f.is_homogeneous_3, to_univariate_nat_degree_le f.is_homogeneous_2, to_univariate_is_coprime f, ?_, ?_, mulVec_apply_x f,
    mulVec_one_x f, eval_pair_nonvanishing f, eval_pair_smul f⟩
  · rw [to_univariate_coeff_degree f.is_homogeneous_3, to_univariate_coeff_degree f.is_homogeneous_2]
    exact leading_coeff_pair_nonzero_diophantine_approximation_main_2 f
  · intro k
    exact ⟨(to_univariate_coeff_diophantine_approximation_main_2 f.is_homogeneous_3 k).symm, (to_univariate_coeff_diophantine_approximation_main_2 f.is_homogeneous_2 k).symm⟩


theorem eval_pair_at_one_zero (f : coprime_homogeneous_pair K de) :
    f.base_tag_true ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := eval2_at_one_zero (RingHom.id K) f.is_homogeneous_3
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := eval2_at_one_zero (RingHom.id K) f.is_homogeneous_2
  funext i
  fin_cases i <;> simp [coprime_homogeneous_pair.base_tag_true, h0, h1]

theorem cross_product_zero_diophantine_approximation_main_2 (w : Fin 2 → K) (y : Option K) (h : slope_from_pair w = y) :
    option_to_vector y 1 * w 0 - option_to_vector y 0 * w 1 = 0 := by
  subst h
  unfold slope_from_pair
  split_ifs with h1
  · simp [option_to_vector, h1]
  · simp [option_to_vector, h1]

theorem nonzero_diophantine_approximation_main_2 (y : Option K) : option_to_vector y 0 ≠ 0 ∨ option_to_vector y 1 ≠ 0 := by
  cases y with
  | none => left; simp [option_to_vector]
  | some b => right; simp [option_to_vector]

theorem count_scaled (P Q : K[X]) (hde : 1 ≤ de) (h_divides : P.natDegree ≤ de) (hq_exists : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (y_is_nonzero parameter_y_at_least_one : K)
    (hy : y_is_nonzero ≠ 0 ∨ parameter_y_at_least_one ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → parameter_y_at_least_one * P.eval a - y_is_nonzero * Q.eval a = 0)
    (hnone : none ∈ T → parameter_y_at_least_one * P.coeff de - y_is_nonzero * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C parameter_y_at_least_one * P - Polynomial.C y_is_nonzero * Q
  have h_has_fderiv_2 : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans h_divides)
      ((Polynomial.natDegree_C_mul_le _ _).trans hq_exists))
  have r_nonneg : R ≠ 0 := by
    intro h0
    have e : Polynomial.C parameter_y_at_least_one * P = Polynomial.C y_is_nonzero * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : parameter_y_at_least_one = 0
      · have hy0 : y_is_nonzero ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have h_log_height_nonneg_2 : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [h_log_height_nonneg_2, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [h_log_height_nonneg_2]⟩
      · have hPc : P = Polynomial.C (parameter_y_at_least_one⁻¹ * y_is_nonzero) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (parameter_y_at_least_one⁻¹ * y_is_nonzero) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_log_height_nonneg_2 : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots r_nonneg, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne h_has_fderiv_2 fun heq => r_nonneg ?_
      rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
      simpa [R] using hnone hn
    have hT : T ⊆ insert none (R.roots.toFinset.image some) := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    calc T.card ≤ (insert none (R.roots.toFinset.image some)).card := Finset.card_le_card hT
      _ ≤ (R.roots.toFinset.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.roots.toFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ R.roots.card + 1 := by gcongr; exact Multiset.toFinset_card_le _
      _ ≤ R.natDegree + 1 := by gcongr; exact Polynomial.card_roots' _
      _ ≤ de := by omega
  · have hT : T ⊆ R.roots.toFinset.image some := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · subst h; exact absurd hx hn
      · exact Finset.mem_image_of_mem _ ha
    calc T.card ≤ (R.roots.toFinset.image some).card := Finset.card_le_card hT
      _ ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ de := h_has_fderiv_2

theorem fiber_cardinality_bound_instance : compatible_valuation_family_structure.fiber_cardinality_bound_main_implication_chains := by
  intro K _ de f y T hde hT
  refine count_scaled (regular_add_scalar f.F) (regular_add_scalar f.G) hde (to_univariate_nat_degree_le f.is_homogeneous_3) (to_univariate_nat_degree_le f.is_homogeneous_2)
    (to_univariate_is_coprime f) ?_ (option_to_vector y 0) (option_to_vector y 1) (nonzero_diophantine_approximation_main_2 y) T ?_ ?_
  · rw [to_univariate_coeff_degree f.is_homogeneous_3, to_univariate_coeff_degree f.is_homogeneous_2]
    exact leading_coeff_pair_nonzero_diophantine_approximation_main_2 f
  · intro a ha
    have h0 : mapped_sub f (some a) = y := hT (some a) ha
    have hp : option_to_vector (some a) = ![a, 1] := rfl
    rw [mapped_sub, hp, mulVec_one_x] at h0
    have h := cross_product_zero_diophantine_approximation_main_2 _ y h0
    simpa using h
  · intro hn
    have h0 : mapped_sub f none = y := hT none hn
    have hp : option_to_vector (none : Option K) = ![1, 0] := rfl
    rw [mapped_sub, hp, eval_pair_at_one_zero] at h0
    have h := cross_product_zero_diophantine_approximation_main_2 _ y h0
    simpa [to_univariate_coeff_degree f.is_homogeneous_3, to_univariate_coeff_degree f.is_homogeneous_2] using h

def comp {a b e : ℕ} (f : coprime_homogeneous_pair K a) (g : coprime_homogeneous_pair K b) (h : e = b * a) : coprime_homogeneous_pair K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  is_homogeneous_3 := by
    rw [h]
    exact f.is_homogeneous_3.aeval _ fun i => by fin_cases i <;> simp [g.is_homogeneous_3, g.is_homogeneous_2]
  is_homogeneous_2 := by
    rw [h]
    exact f.is_homogeneous_2.aeval _ fun i => by fin_cases i <;> simp [g.is_homogeneous_3, g.is_homogeneous_2]
  lie_module_property v fatou_component := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.lie_module_property
    intro h0
    rcases g.lie_module_property v fatou_component with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem comp_eval_commutes_homogeneous_system_evaluation {a b e : ℕ} (f : coprime_homogeneous_pair K a) (g : coprime_homogeneous_pair K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).base_tag_true v = f.base_tag_true (g.base_tag_true v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.base_tag_true v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.base_tag_true v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.base_tag_true v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def identity_pair (e : ℕ) (h : e = 1) : coprime_homogeneous_pair K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  is_homogeneous_3 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  is_homogeneous_2 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  lie_module_property v fatou_component := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply fatou_component
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem identity_pair_eval (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (identity_pair (K := K) e h).base_tag_true v = v := by
  funext i
  fin_cases i <;> simp [coprime_homogeneous_pair.base_tag_true, identity_pair]

noncomputable def cross_level (f : coprime_homogeneous_pair K de) : (n : ℕ) → coprime_homogeneous_pair K (de ^ n)
  | 0 => identity_pair _ (pow_zero de)
  | n + 1 => comp f (cross_level f n) (pow_succ de n)

theorem iterate_morphism_eval (f : coprime_homogeneous_pair K de) (n : ℕ) (v : Fin 2 → K) : (cross_level f n).base_tag_true v = f.base_tag_true^[n] v := by
  induction n with
  | zero => rw [cross_level]; exact identity_pair_eval _ _ v
  | succ n ih => rw [cross_level, comp_eval_commutes_homogeneous_system_evaluation, ih, Function.iterate_succ_apply']

theorem eigenvalue_scaling_condition_holds : compatible_valuation_family_structure.transfer_structure_and_integral_closure := fun _ _ _ n f => ⟨cross_level f n, iterate_morphism_eval f n⟩

theorem pair_base_change_existence_instance : compatible_valuation_family_structure.pair_base_change_existence := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.is_homogeneous_3.map s
  · simpa using f.is_homogeneous_2.map s
  · intro v fatou_component
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact eval_pair_nonzero f _ v fatou_component

end M
end height_comparison_framework
