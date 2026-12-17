module
public import Proofs.hasse_derivative_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

namespace implies_derivation_adjustment

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image]
  · simpa only [coeff_rename_mapDomain f hf] using hP.2
  · intro d _ d' _ h
    exact Finsupp.mapDomain_injective hf h

private lemma optionEquiv_coeff {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : bounded_height_number_field_structure g P) (k : ℕ) : bounded_height_number_field_structure g ((optionEquivLeft ℤ σ P).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ P k).trans hP.1, le_trans ?_ hP.2⟩
  simp only [optionEquivLeft_coeff_coeff]
  rw [← Finset.sum_image (g := fun d : σ →₀ ℕ => d.optionElim k) (f := fun e => (P.coeff e).natAbs)]
  · apply Finset.sum_le_sum_of_subset
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    rw [mem_support_iff, ← optionEquivLeft_coeff_coeff]
    exact mem_support_iff.1 hd
  · intro d _ d' _ h
    ext x
    simpa using DFunLike.congr_fun h (some x)

private lemma derivation_vanishes_on_specialized_coeff {Ω γ κ : Type} [Field Ω] [CharZero Ω] (w : Derivation ℚ Ω Ω)
    (y : γ → Ω) (hy : ∀ k, w (y k) = 0) (q : MvPolynomial (γ ⊕ κ) ℤ) (α : κ →₀ ℕ) :
    w ((aeval (Sum.elim (fun k => C (y k)) X) q : MvPolynomial κ Ω).coeff α) = 0 := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C n =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    rcases i with k | i
    · rw [Sum.elim_inl, mul_comm, coeff_C_mul, Derivation.leibniz, hp, hy, smul_zero, smul_zero,
        add_zero]
    · rw [Sum.elim_inr, mul_comm, coeff_X_mul']
      split_ifs
      · exact hp _
      · exact w.map_zero

private lemma eval_aeval_commute_degree_preservation_and_evaluation {Ω γ κ : Type} [CommRing Ω] (y : γ → Ω) (t : κ → Ω)
    (q : MvPolynomial (γ ⊕ κ) ℤ) :
    eval t (aeval (Sum.elim (fun k => C (y k)) X) q) = aeval (Sum.elim y t) q := by
  induction q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | i <;> simp [hp]

private lemma option_map_eval_identity {Ω σ : Type} [CommRing Ω] (w : σ → Ω) (x : Ω)
    (P : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ P).map (aeval w).toRingHom).eval x = aeval (fun o => o.elim x w) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq =>
    simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢
    simp [hp, hq]
  | mul_X p o hp =>
    simp only [AlgHom.toRingHom_eq_coe] at hp ⊢
    rcases o with _ | i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private def sum_option_swap {γ κ : Type} : γ ⊕ Option κ → Option (γ ⊕ κ) :=
  Sum.elim (fun k => some (Sum.inl k)) fun o => o.map Sum.inr

private lemma sum_option_swap_injective {γ κ : Type} :
    Function.Injective (sum_option_swap (γ := γ) (κ := κ)) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [sum_option_swap]

private lemma optionEquiv_subst_map {Ω γ κ : Type} [CommRing Ω] (y : γ → Ω)
    (G : MvPolynomial (γ ⊕ Option κ) ℤ) :
    optionEquivLeft Ω κ (subst y G) =
      (optionEquivLeft ℤ (γ ⊕ κ) (rename sum_option_swap G)).map
        (aeval (Sum.elim (fun k => C (y k)) X)).toRingHom := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with k | _ | i <;>
      simp [hp, sum_option_swap, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]


private lemma bound_576_b9_le_pow_32m {m b : ℕ} (hm : 6 ≤ m) (hb : b ≤ 2 ^ (m + 1)) : 576 * b ^ 9 ≤ 2 ^ (32 * m) :=
  calc 576 * b ^ 9 ≤ 2 ^ 10 * (2 ^ (m + 1)) ^ 9 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hb 9)
    _ = 2 ^ (10 + (m + 1) * 9) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (32 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma bound_c_b1_19_le_pow_32m {m b c : ℕ} (hm : 6 ≤ m) (hb : b ≤ 2 ^ (m + 1)) (hc : c ≤ (2 ^ m) ^ 2) :
    c * (b + 1) ^ 19 ≤ 2 ^ (32 * m) := by
  have h1 : b + 1 ≤ 2 ^ (m + 2) := by
    have := Nat.one_le_two_pow (n := m + 1)
    rw [pow_succ 2 (m + 1)]
    omega
  calc c * (b + 1) ^ 19 ≤ (2 ^ m) ^ 2 * (2 ^ (m + 2)) ^ 19 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 19)
    _ = 2 ^ (m * 2 + (m + 2) * 19) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (32 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma bound_2_pow_m_le_pow_M (m M : ℕ) (hm : 6 ≤ m) (h : 32 * m ≤ M) : 2 * 2 ^ m ≤ 2 ^ M := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma lift (hF : option_variable_elimination_height_bound_roth_theorem) {Ω γ : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (A : ℕ)
    (hA : 6 ≤ A) (y : γ → Ω) : ∀ (j : ℕ) (t : Fin j → Ω) (v : Fin j → Derivation ℚ Ω Ω),
    (∀ i k, v i (t k) = 0 ↔ i ≠ k) → (∀ i k, v i (y k) = 0) →
    ∀ (k : ℕ) (S : Finset (MvPolynomial (γ ⊕ Fin j) ℤ)), S.card ≤ 2 ^ (32 ^ k * A) →
    (∀ s ∈ S, bounded_height_number_field_structure (2 ^ (32 ^ k * A)) s) →
    ∃ S₀ : Finset (MvPolynomial γ ℤ), S₀.card ≤ 2 ^ (32 ^ (k + j) * A) ∧
      (∀ s ∈ S₀, bounded_height_number_field_structure (2 ^ (32 ^ (k + j) * A)) s) ∧
      ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : valuation_subring_structure O N) (D : Derivation ℚ Ω Ω),
        2 ^ (32 ^ (k + j) * A) ≤ N →
        (∀ P, bounded_height_number_field_structure (2 ^ (32 ^ (k + j) * A)) P →
          aeval (Sum.elim y t) P = 0 ∨ aeval (Sum.elim y t) P ∈ 𝒲.H) →
        (∀ s ∈ S₀, 𝒲.witt_congruence_pair D (aeval y s)) →
        ∃ c : Fin j → Ω, ∀ s ∈ S, 𝒲.witt_congruence_pair (D + ∑ i, c i • v i) (aeval (Sum.elim y t) s) := by
  intro j
  induction j with
  | zero =>
    intro t v _ _ k S hS hb
    classical
    have hinj : Function.Injective (Sum.elim id (Fin.elim0 : Fin 0 → γ)) := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl h
      · exact b.elim0
      · exact a.elim0
      · exact a.elim0
    have hy0 : y ∘ Sum.elim id (Fin.elim0 : Fin 0 → γ) = Sum.elim y t := by
      funext x
      rcases x with x | x
      · rfl
      · exact x.elim0
    refine ⟨S.image (rename (Sum.elim id Fin.elim0)), (Finset.card_image_le).trans hS, ?_, ?_⟩
    · intro s' hs'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
      exact height_rename_injective_number_field_approximation_and_witt_vectors hinj (hb s hs)
    · intro O N 𝒲 D _ _ h_regulator_bound
      refine ⟨Fin.elim0, fun s hs => ?_⟩
      have := h_regulator_bound _ (Finset.mem_image_of_mem _ hs)
      rw [aeval_rename, hy0] at this
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using this
  | succ j ih =>
    intro t v frame_derivative_formula hy k S hS hb
    classical
    set m := 32 ^ k * A with h_m_def
    have hm : 6 ≤ m := by
      have : 1 ≤ 32 ^ k := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have module_hom : 32 ^ (k + 1) * A = 32 * m := by rw [pow_succ]; ring
    have hkj : k + (j + 1) = k + 1 + j := by omega
    set M := 32 ^ (k + 1 + j) * A with matrix_def_proof
    have m_le_threshold : 32 * m ≤ M := by
      rw [← module_hom]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    let f : γ ⊕ Fin (j + 1) → Option (γ ⊕ Fin j) :=
      Sum.elim (fun k => some (Sum.inl k)) fun i => (finSuccEquiv j i).map Sum.inr
    let g : Option (γ ⊕ Fin j) → γ ⊕ Fin (j + 1) :=
      fun o => o.elim (Sum.inr 0) (Sum.map id Fin.succ)
    let y' : Option (γ ⊕ Fin j) → Ω := fun o => o.elim (t 0) (Sum.elim y (t ∘ Fin.succ))
    have hgf : Function.LeftInverse g f := by
      rintro (a | i)
      · rfl
      · induction i using Fin.cases <;> simp [f, g]
    have hfg : Function.LeftInverse f g := by
      rintro (_ | a | a)
      · simp [f, g]
      · rfl
      · simp [f, g]
    have hg : Function.Injective g := hfg.injective
    have hyf : y' ∘ f = Sum.elim y t := by
      funext x
      rcases x with a | i
      · rfl
      · induction i using Fin.cases <;> simp [f, y']
    have hyg : Sum.elim y t ∘ g = y' := by
      funext o
      rcases o with _ | a | a <;> rfl
    have corollary_Q : (0 : ℕ) < 2 ^ m := by positivity
    obtain ⟨S', span_subset_witness, h_cover_22, hS'⟩ := hF Ω (γ ⊕ Fin j) y' (v 0) (2 ^ m) (S.image (rename f)) corollary_Q
      (fun h => (frame_derivative_formula 0 0).1 h rfl)
      (by
        rintro (a | i)
        · exact hy 0 a
        · exact (frame_derivative_formula 0 i.succ).2 (Fin.succ_ne_zero i).symm)
      (by
        intro s' hs'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
        exact height_rename_injective_number_field_approximation_and_witt_vectors hgf.injective (hb s hs))
    have imag_lower_bound : (S.image (rename f)).card ≤ 2 ^ m := (Finset.card_image_le).trans hS
    obtain ⟨S₀, h_s0_exists, h_inductive_bound_2, h_regulator_bound⟩ := ih (t ∘ Fin.succ) (v ∘ Fin.succ)
      (fun i k => by simpa using frame_derivative_formula i.succ k.succ) (fun i k => hy i.succ k) (k + 1) S'
      (module_hom ▸ span_subset_witness.trans (bound_c_b1_19_le_pow_32m hm (pow_succ' 2 m).ge (Nat.pow_le_pow_left imag_lower_bound 2)))
      (fun s hs => module_hom ▸ poly_degree_monotone_algebraic_independence_bounding (bound_576_b9_le_pow_32m hm (pow_succ' 2 m).ge) (h_cover_22 s hs))
    rw [hkj]
    refine ⟨S₀, h_s0_exists, h_inductive_bound_2, ?_⟩
    intro O N 𝒲 D hN hH h_intro_127
    obtain ⟨c', hc'⟩ := h_regulator_bound O N 𝒲 D hN
      (fun P hP => by
        have := hH _
          (height_rename_injective_number_field_approximation_and_witt_vectors (Sum.map_injective.2 ⟨Function.injective_id, Fin.succ_injective _⟩) hP)
        rwa [aeval_rename, Sum.elim_comp_map] at this) h_intro_127
    obtain ⟨c, hc⟩ := hS' O N 𝒲 (D + ∑ i, c' i • (v ∘ Fin.succ) i)
      ((bound_2_pow_m_le_pow_M m _ hm m_le_threshold).trans hN)
      (fun P hP => by
        have := hH _ (poly_degree_monotone_algebraic_independence_bounding (bound_2_pow_m_le_pow_M m _ hm m_le_threshold)
          (height_rename_injective_number_field_approximation_and_witt_vectors hg hP))
        rwa [aeval_rename, hyg] at this) hc'
    refine ⟨Fin.cons c c', fun s hs => ?_⟩
    have := hc _ (Finset.mem_image_of_mem _ hs)
    rw [aeval_rename, hyf] at this
    convert this using 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    abel

private lemma nat_succ_le_pow_two (a : ℕ) : a + 1 ≤ 2 ^ (Nat.log 2 a + 6) :=
  (Nat.lt_pow_succ_log_self (by norm_num) a).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

end implies_derivation_adjustment

open implies_derivation_adjustment in
theorem derivation_adjustment_main_result : implies_derivation_adjustment := by
  intro submatrix_inv_mul_eq_id hRS hF Ω γ ι _ _ _ _ r a y t ξ v hι frame_derivative_formula hy hξ
  classical
  choose G approx_comap_prop h_min_spec hGξ using hξ
  set A := Nat.log 2 a + 6 with ha_def_2
  have hA : 6 ≤ A := by omega
  let P : ι → Polynomial (MvPolynomial (γ ⊕ Fin r) ℤ) := fun l => optionEquivLeft ℤ (γ ⊕ Fin r)
    (rename sum_option_swap (G l))
  have hPb : ∀ l k, bounded_height_number_field_structure a ((P l).coeff k) := fun l k =>
    optionEquiv_coeff (height_rename_injective_number_field_approximation_and_witt_vectors sum_option_swap_injective (approx_comap_prop l)) k
  have h_divides : ∀ l, (P l).natDegree ≤ a := fun l => by
    simp only [P, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans
      ((totalDegree_rename_le _ _).trans (approx_comap_prop l).1)
  have hgb : ∀ l, bounded_univariate_poly_of_mv (a + 1) (Polynomial.X * P l) := fun l => by
    refine ⟨(Polynomial.natDegree_mul_le).trans ?_, fun k => ?_⟩
    · have := Polynomial.natDegree_X_le (R := MvPolynomial (γ ⊕ Fin r) ℤ)
      have := h_divides l
      omega
    · rcases k with _ | k
      · rw [Polynomial.coeff_X_mul_zero]
        exact ⟨by simp, by simp⟩
      · rw [Polynomial.coeff_X_mul]
        exact poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ a) (hPb l k)
  choose T h_continuous_4 h_t_upper hT using fun l =>
    hRS Ω (γ ⊕ Fin r) (Sum.elim y t) (a + 1) (Polynomial.X * P l) (Nat.succ_pos a) (hgb l)
  have h_succ_le_pow_two : a + 1 ≤ 2 ^ A := nat_succ_le_pow_two a
  have h_a_plus_one_le_2 : a + 1 ≤ 2 ^ (A + 1) := h_succ_le_pow_two.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨S₀, h_s0_exists, h_inductive_bound_2, h_regulator_bound⟩ := lift hF A hA y r t v frame_derivative_formula hy 1 (Finset.univ.biUnion T)
    (by
      refine (Finset.card_biUnion_le).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun l _ => h_continuous_4 l).trans ?_)
      rw [smul_eq_mul, Finset.card_univ]
      rw [pow_one]
      exact bound_c_b1_19_le_pow_32m hA h_a_plus_one_le_2 ((hι.trans (Nat.le_succ a)).trans (h_succ_le_pow_two.trans (Nat.le_self_pow two_ne_zero _))))
    (fun s hs => by
      obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hs
      rw [pow_one]
      exact poly_degree_monotone_algebraic_independence_bounding (bound_576_b9_le_pow_32m hA h_a_plus_one_le_2) (h_t_upper l s hl))
  have hsize : 2 ^ (32 ^ (1 + r) * A) ≤ tower_exponent_bound_height_bound_roth_theorem r a :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine ⟨S₀, h_s0_exists.trans hsize,
    fun s hs => poly_degree_monotone_algebraic_independence_bounding hsize (h_inductive_bound_2 s hs), ?_⟩
  intro O 𝒲 D hH hS
  obtain ⟨c, hc⟩ := h_regulator_bound O (tower_exponent_bound_height_bound_roth_theorem r a) 𝒲 D hsize (fun P hP => hH P (poly_degree_monotone_algebraic_independence_bounding hsize hP)) hS
  refine ⟨c, fun l => ?_⟩
  have hab : a + 1 ≤ tower_exponent_bound_height_bound_roth_theorem r a :=
    h_succ_le_pow_two.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))
  have hroots := (hT l O (tower_exponent_bound_height_bound_roth_theorem r a) 𝒲 (D + ∑ i, c i • v i) hab
    (fun s hs => hc s (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hs⟩))).2
  let Q := (P l).map (aeval (Sum.elim y t)).toRingHom
  have hQ : Q ≠ 0 := by
    intro h_log_height_nonneg_2
    apply h_min_spec l
    have hR : ∀ k,
        (aeval (Sum.elim (fun k => C (y k)) X) ((P l).coeff k) : MvPolynomial (Fin r) Ω) = 0 :=
      fun k => submatrix_inv_mul_eq_id Ω (Fin r) t v _ frame_derivative_formula
        (fun i α => derivation_vanishes_on_specialized_coeff (v i) y (hy i) _ α)
        (by
          rw [eval_aeval_commute_degree_preservation_and_evaluation]
          have := congrArg (fun p => Polynomial.coeff p k) h_log_height_nonneg_2
          simpa [Q, Polynomial.coeff_map] using this)
    have h0 : optionEquivLeft Ω (Fin r) (subst y (G l)) = 0 := by
      rw [optionEquiv_subst_map]
      ext k : 1
      simpa [Polynomial.coeff_map] using hR k
    exact (optionEquivLeft Ω (Fin r)).injective (h0.trans (map_zero _).symm)
  have is_unit_preserved_under_ring_map : (Polynomial.X * P l).map (aeval (Sum.elim y t)).toRingHom = Polynomial.X * Q := by
    simp only [Q, Polynomial.map_mul, Polynomial.map_X]
  have kernel_nonzero : Polynomial.X * Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ
  have h_eval_zero_8 : Q.eval (ξ l) = 0 := by
    simp only [Q, P]
    rw [option_map_eval_identity, aeval_rename]
    convert hGξ l using 2
    congr 1
    funext x
    rcases x with k | _ | i <;> rfl
  have h1 : ξ l ∈ (Polynomial.X * Q).roots := by
    rw [Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot, Polynomial.eval_mul, h_eval_zero_8, mul_zero]
  have h2 : (0 : Ω) ∈ (Polynomial.X * Q).roots := by
    rw [Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul]
  rw [is_unit_preserved_under_ring_map] at hroots
  simpa using hroots (ξ l) h1 0 h2

end bounded_height_framework.V.height_bound_roth_theorem
