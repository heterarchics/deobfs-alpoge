module
public import Proofs.noether_schwartz_fiber

@[expose] public section

noncomputable section
open MvPolynomial

namespace bounded_height_framework.option_elimination_reduction

variable {σ κ K : Type} [Field K] [Fintype κ]

private def bounded_degree_representable_by (c : κ → MvPolynomial σ K) (d : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∃ H : κ → MvPolynomial σ K, (∀ i, (H i).totalDegree ≤ d) ∧ p = ∑ i, c i * H i

variable {c : κ → MvPolynomial σ K}

private lemma bounded_degree_representable_by.integrable_zero_2 (d : ℕ) : bounded_degree_representable_by c d 0 :=
  ⟨0, fun _ => by simp, by simp⟩

private lemma bounded_degree_representable_by.add {d : ℕ} {p q : MvPolynomial σ K} (hp : bounded_degree_representable_by c d p)
    (hq : bounded_degree_representable_by c d q) : bounded_degree_representable_by c d (p + q) := by
  obtain ⟨H, hH, rfl⟩ := hp
  obtain ⟨H', h_apply_11, rfl⟩ := hq
  exact ⟨H + H', fun i => (totalDegree_add _ _).trans (max_le (hH i) (h_apply_11 i)), by
    simp [mul_add, Finset.sum_add_distrib]⟩

private lemma bounded_degree_representable_by.mono {d e : ℕ} {p : MvPolynomial σ K} (hp : bounded_degree_representable_by c d p) (hde : d ≤ e) :
    bounded_degree_representable_by c e p := by
  obtain ⟨H, hH, rfl⟩ := hp
  exact ⟨H, fun i => (hH i).trans hde, rfl⟩

private lemma bounded_degree_representable_by.le_mul_left_mono {d e : ℕ} {p r : MvPolynomial σ K} (hp : bounded_degree_representable_by c d p)
    (hr : r.totalDegree ≤ e) : bounded_degree_representable_by c (e + d) (r * p) := by
  obtain ⟨H, hH, rfl⟩ := hp
  refine ⟨fun i => r * H i, fun i => (totalDegree_mul _ _).trans (add_le_add hr (hH i)), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma bounded_degree_representable_by.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {d : ℕ} (s : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ j ∈ s, bounded_degree_representable_by c d (p j)) : bounded_degree_representable_by c d (∑ j ∈ s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_degree_representable_by.integrable_zero_2 d
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hp j (Finset.mem_insert_self _ _)).add (ih fun k hk => hp k (Finset.mem_insert_of_mem hk))

private lemma bounded_degree_representable_by.span_insert_one_pow_subset {G : ℕ} {a b : MvPolynomial σ K} (hab : bounded_degree_representable_by c 0 (a - b))
    (ha : a.totalDegree ≤ G) (hb : b.totalDegree ≤ G) (e : ℕ) :
    bounded_degree_representable_by c (e * G) (a ^ e - b ^ e) := by
  induction e with
  | zero => simpa using bounded_degree_representable_by.integrable_zero_2 0
  | succ e ih =>
    have hae : (a ^ e).totalDegree ≤ e * G :=
      (totalDegree_pow a e).trans (Nat.mul_le_mul_left e ha)
    have h1 := (hab.le_mul_left_mono hae).mono (show e * G + 0 ≤ (e + 1) * G by nlinarith)
    have h2 := (ih.le_mul_left_mono hb).mono (show G + e * G ≤ (e + 1) * G by nlinarith)
    have := h1.add h2
    convert this using 1
    ring

private lemma bounded_degree_representable_by.bounded_degree_representable_prod_diff {ι : Type} {G : ℕ} {a b : ι → MvPolynomial σ K}
    (hab : ∀ j, bounded_degree_representable_by c 0 (a j - b j)) (ha : ∀ j, (a j).totalDegree ≤ G)
    (hb : ∀ j, (b j).totalDegree ≤ G) (e : ι → ℕ) (s : Finset ι) :
    bounded_degree_representable_by c ((∑ j ∈ s, e j) * G) (∏ j ∈ s, a j ^ e j - ∏ j ∈ s, b j ^ e j) := by
  classical
  have total_coeff_degree : ∀ (x : ι → MvPolynomial σ K), (∀ j, (x j).totalDegree ≤ G) → ∀ t : Finset ι,
      (∏ j ∈ t, x j ^ e j).totalDegree ≤ (∑ j ∈ t, e j) * G := by
    intro x hx t
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hx j))
  induction s using Finset.induction_on with
  | empty => simpa using bounded_degree_representable_by.integrable_zero_2 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 := ((bounded_degree_representable_by.span_insert_one_pow_subset (hab j) (ha j) (hb j) (e j)).le_mul_left_mono (total_coeff_degree a ha s)).mono
      (show (∑ k ∈ s, e k) * G + e j * G ≤ (e j + ∑ k ∈ s, e k) * G by nlinarith)
    have h2 := (ih.le_mul_left_mono ((totalDegree_pow (b j) (e j)).trans (Nat.mul_le_mul_left _ (hb j)))).mono
      (show e j * G + (∑ k ∈ s, e k) * G ≤ (e j + ∑ k ∈ s, e k) * G by nlinarith)
    have := h1.add h2
    convert this using 1
    ring

private lemma bounded_degree_representable_by.bounded_degree_representable_aeval_diff {ι : Type} [Fintype ι] {G : ℕ} {a b : ι → MvPolynomial σ K}
    (hab : ∀ j, bounded_degree_representable_by c 0 (a j - b j)) (ha : ∀ j, (a j).totalDegree ≤ G)
    (hb : ∀ j, (b j).totalDegree ≤ G) (q : MvPolynomial ι K) :
    bounded_degree_representable_by c (q.totalDegree * G) (aeval a q - aeval b q) := by
  simp only [aeval_def, eval₂_eq', ← Finset.sum_sub_distrib, ← mul_sub]
  refine bounded_degree_representable_by.height_sum_le_bounded_arithmetic_instances_3 _ _ fun d hd => ?_
  have h_q_in_omega_set : (∑ j, d j) ≤ q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have := ((bounded_degree_representable_by.bounded_degree_representable_prod_diff hab ha hb d Finset.univ).le_mul_left_mono
    (totalDegree_C (q.coeff d)).le).mono (show 0 + (∑ j, d j) * G ≤ q.totalDegree * G by
      simpa using Nat.mul_le_mul_right G h_q_in_omega_set)
  simpa [MvPolynomial.algebraMap_eq] using this


private def shift_to_option_variable {ι : Type} (f : κ → MvPolynomial ι K) : κ → MvPolynomial (Option ι) K :=
  fun i => X none * rename some (f i)

omit [Fintype κ] in
private lemma rename_some_eq_const {ι : Type} (p : MvPolynomial ι K) :
    optionEquivLeft K ι (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp, optionEquivLeft_X_some]

private lemma nullstellensatz_core {ι : Type} {n g E : ℕ} (f : κ → MvPolynomial ι K)
    (ψ : Fin n → MvPolynomial (Option ι) K) (ℓ : Fin n → MvPolynomial ι K)
    (hψ : ∀ j, (ψ j).totalDegree ≤ g + 1) (hℓ : ∀ j, (ℓ j).totalDegree ≤ 1)
    (h_shifted_bdr : ∀ j, bounded_degree_representable_by (shift_to_option_variable f) 0 (ψ j - rename some (ℓ j)))
    (m : Polynomial (MvPolynomial (Fin n) K)) (hm : m.Monic)
    (total_coeff_degree : ∀ k ≤ m.natDegree, (m.coeff k).totalDegree + k ≤ E)
    (bounded_integral_power_and_root : m.eval₂ (aeval ψ).toRingHom (X none) = 0) :
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ E * (g + 1)) ∧ ∑ i, h i * f i = 1 := by
  have hb : ∀ j, (rename some (ℓ j) : MvPolynomial (Option ι) K).totalDegree ≤ g + 1 :=
    fun j => (totalDegree_rename_le _ _).trans ((hℓ j).trans (by omega))
  have hdiff : bounded_degree_representable_by (shift_to_option_variable f) (E * (g + 1)) (m.eval₂ (aeval ψ).toRingHom (X none) -
      m.eval₂ (aeval fun j => rename some (ℓ j)).toRingHom (X none)) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    refine bounded_degree_representable_by.height_sum_le_bounded_arithmetic_instances_3 _ _ fun k hk => ?_
    have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← sub_mul]
    have hX : ((X none : MvPolynomial (Option ι) K) ^ k).totalDegree ≤ k :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    have := (bounded_degree_representable_by.bounded_degree_representable_aeval_diff h_shifted_bdr hψ hb (m.coeff k)).le_mul_left_mono hX
    have hbound : k + (m.coeff k).totalDegree * (g + 1) ≤ E * (g + 1) := by nlinarith [total_coeff_degree k hk']
    have h2 := this.mono hbound
    rw [mul_comm (X none ^ k)] at h2
    exact h2
  rw [bounded_integral_power_and_root, zero_sub] at hdiff
  obtain ⟨H, hH, hsum⟩ := hdiff
  have hL : optionEquivLeft K ι (m.eval₂ (aeval fun j => rename some (ℓ j)).toRingHom (X none)) =
      m.map (aeval ℓ).toRingHom := by
    have := Polynomial.hom_eval₂ m (aeval fun j => rename some (ℓ j)).toRingHom
      (optionEquivLeft K ι).toRingEquiv.toRingHom (X none)
    refine this.trans ?_
    rw [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, optionEquivLeft_X_none]
    have hcomp : ((optionEquivLeft K ι : MvPolynomial (Option ι) K →+* _).comp
        (aeval fun j => rename some (ℓ j)).toRingHom) =
        (Polynomial.C : MvPolynomial ι K →+* _).comp (aeval ℓ : MvPolynomial (Fin n) K →ₐ[K] _).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · simp [optionEquivLeft_C]
      · simp [rename_some_eq_const]
    rw [hcomp]
    rfl
  have key := congrArg (fun p => (optionEquivLeft K ι p).coeff m.natDegree) hsum
  simp only [map_neg, hL, Polynomial.coeff_neg, Polynomial.coeff_map, hm.coeff_natDegree, map_one, map_sum,
    map_mul, shift_to_option_variable, optionEquivLeft_X_none, rename_some_eq_const, Polynomial.finsetSum_coeff] at key
  cases hN : m.natDegree with
  | zero =>
    rw [hN] at key
    simp at key
  | succ N =>
    rw [hN] at key
    simp only [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at key
    refine ⟨fun i => -((optionEquivLeft K ι (H i)).coeff N), fun i => ?_, ?_⟩
    · rw [totalDegree_neg]
      exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (hH i)
    · simp only [neg_mul, Finset.sum_neg_distrib]
      rw [← neg_eq_iff_eq_neg.mpr key.symm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma bezout_from_no_common_zero {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι K)
    (hf : ∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) :
    ∃ c : κ → MvPolynomial ι K, ∑ i, c i * f i = 1 := by
  rw [← Ideal.mem_span_range_iff_exists_fun]
  by_contra h1
  have hI : Ideal.span (Set.range f) ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field m
  have : Module.Finite K (MvPolynomial ι K ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let φ : (MvPolynomial ι K ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨i, hi⟩ := hf (fun l => φ (Ideal.Quotient.mk m (X l)))
  apply hi
  have : ∀ p : MvPolynomial ι K, aeval (fun l => φ (Ideal.Quotient.mk m (X l))) p = φ (Ideal.Quotient.mkₐ K m p) := by
    intro p
    rw [← AlgHom.comp_apply]
    congr 1
    ext l
    simp
  rw [this, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span ⟨i, rfl⟩)), map_zero]

private lemma adjoin_full_from_bezout {K ι κ : Type} [Field K] [Fintype κ] (f u : κ → MvPolynomial ι K)
    (hu : ∑ i, u i * f i = 1) :
    Algebra.adjoin K (Set.range (Sum.elim (fun l => X (some l)) (fun i => X none * rename some (f i)) :
      ι ⊕ κ → MvPolynomial (Option ι) K)) = ⊤ := by
  set S := Algebra.adjoin K (Set.range (Sum.elim (fun l => X (some l)) (fun i => X none * rename some (f i)) :
      ι ⊕ κ → MvPolynomial (Option ι) K))
  have h_aeval_eq_13 : ∀ p : MvPolynomial ι K, rename some p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using S.algebraMap_mem a
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p l hp =>
      rw [map_mul, rename_X]
      exact S.mul_mem hp (Algebra.subset_adjoin ⟨Sum.inl l, rfl⟩)
  rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff, Set.range_subset_iff]
  intro o
  cases o with
  | some l => exact Algebra.subset_adjoin ⟨Sum.inl l, rfl⟩
  | none =>
    have : (X none : MvPolynomial (Option ι) K) = ∑ i, rename some (u i) * (X none * rename some (f i)) := by
      calc (X none : MvPolynomial (Option ι) K) = X none * rename some (∑ i, u i * f i) := by simp [hu]
        _ = _ := by rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [this]
    exact S.sum_mem fun i _ => S.mul_mem (h_aeval_eq_13 _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)

private lemma alg_indep_card_eq_dim {K σ : Type} [Field K] [Fintype σ] {n : ℕ}
    {ψ : Fin n → MvPolynomial σ K} (hψ : AlgebraicIndependent K ψ)
    (hint : Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) (MvPolynomial σ K)) :
    n = Fintype.card σ := by
  have h1 : IsTranscendenceBasis K ψ := hψ.isTranscendenceBasis_iff_isAlgebraic.mpr inferInstance
  have h2 : IsTranscendenceBasis K (X : σ → MvPolynomial σ K) := by
    refine (algebraicIndependent_X σ K).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    exact ⟨fun x => by
      exact isAlgebraic_algebraMap (R := Algebra.adjoin K (Set.range (X : σ → MvPolynomial σ K)))
        (⟨x, by rw [adjoin_range_X]; trivial⟩)⟩
  have := h1.cardinalMk_eq h2
  simpa using this

private lemma integral_element_has_monic_factor {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {n : ℕ}
    {ψ : Fin n → A} (hψ : AlgebraicIndependent K ψ) {z : A}
    (hz : IsIntegral (Algebra.adjoin K (Set.range ψ)) z) {W : Polynomial (MvPolynomial (Fin n) K)}
    (hW : W.eval₂ (aeval ψ).toRingHom z = 0) :
    ∃ m : Polynomial (MvPolynomial (Fin n) K), m.Monic ∧ m ∣ W ∧ m.eval₂ (aeval ψ).toRingHom z = 0 := by
  let _ : Algebra (MvPolynomial (Fin n) K) A := (aeval ψ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) A) := hψ
  have : Module.IsTorsionFree (MvPolynomial (Fin n) K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hz' : IsIntegral (MvPolynomial (Fin n) K) z := by
    obtain ⟨p, hp, hpz⟩ := hz
    refine ⟨p.map hψ.aevalEquiv.symm.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpz using 2
    ext b
    change aeval ψ (hψ.aevalEquiv.symm b) = (b : A)
    rw [← hψ.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  exact ⟨minpoly _ z, minpoly.monic hz', minpoly.isIntegrallyClosed_dvd hz' hW, minpoly.aeval _ z⟩

private def lift_to_option_mvpolynomial {ι : Type} (f : κ → MvPolynomial ι K) : ι ⊕ κ → MvPolynomial (Option ι) K :=
  Sum.elim (fun l => X (some l)) (shift_to_option_variable f)

private lemma span_degree_bound_with_linear_correction {ι : Type} [Fintype ι] {g : ℕ} (f : κ → MvPolynomial ι K)
    (hf : ∀ i, (f i).totalDegree ≤ g) {p : MvPolynomial (Option ι) K}
    (hp : p ∈ Submodule.span K (Set.range (lift_to_option_mvpolynomial f))) :
    p.totalDegree ≤ g + 1 ∧ ∃ ℓ : MvPolynomial ι K, ℓ.totalDegree ≤ 1 ∧
      bounded_degree_representable_by (shift_to_option_variable f) 0 (p - rename some ℓ) := by
  refine ⟨?_, ?_⟩
  · have hle : Submodule.span K (Set.range (lift_to_option_mvpolynomial f)) ≤ restrictTotalDegree (Option ι) K (g + 1) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      rintro (l | i)
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        simp [lift_to_option_mvpolynomial, totalDegree_X]
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, add_comm]
        exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (hf i)) 1
    exact (mem_restrictTotalDegree _ _ _).mp (hle hp)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp
    refine ⟨∑ l, a (Sum.inl l) • X l, ?_, fun i => C (a (Sum.inr i)), fun i => by simp, ?_⟩
    · exact (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun l _ => (totalDegree_smul_le _ _).trans (by simp [totalDegree_X]))
    · rw [Fintype.sum_sum_type]
      simp only [lift_to_option_mvpolynomial, Sum.elim_inl, Sum.elim_inr, map_sum, map_smul, rename_X, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul, mul_comm]

theorem main_result_102 : implication_chain_base := by
  intro h_shift_integrality h_nm K ι κ _ _ _ _ g f hf house_zero_eq_zero_house_function_and_theta_polynomials
  classical
  obtain ⟨u, hu⟩ := bezout_from_no_common_zero f house_zero_eq_zero_house_function_and_theta_polynomials
  obtain ⟨n, ψ, hind, h_deformation, hint⟩ := h_shift_integrality K (MvPolynomial (Option ι) K) (ι ⊕ κ) (lift_to_option_mvpolynomial f)
    (adjoin_full_from_bezout f u hu)
  have hn : n = Fintype.card (Option ι) := alg_indep_card_eq_dim hind hint
  choose h_embed ℓ hℓ h_shifted_bdr using fun j => span_degree_bound_with_linear_correction f hf (h_deformation j)
  let e : Option ι ≃ Fin n := Fintype.equivFinOfCardEq hn.symm
  obtain ⟨W, h_w_nonneg, w_integral_x, h_w_le_truncation⟩ := h_nm K (Option ι) (g + 1)
    (fun o => o.elim (X none) fun o' => ψ (e o')) (Nat.succ_pos g) (by
      rintro (_ | o)
      · simp [totalDegree_X]
      · exact h_embed _)
  set E := (Fintype.card (Option ι) + 1) * (g + 1) ^ Fintype.card (Option ι) with hE
  set W₂ := rename (Option.map e) W with hW₂
  have w2_ne_zero : W₂ ≠ 0 := fun h => h_w_nonneg (rename_injective _ (Option.map_injective e.injective) (by
    rw [← hW₂, h, map_zero]))
  have total_degree_le : W₂.totalDegree ≤ E := (totalDegree_rename_le _ _).trans w_integral_x
  have h_aeval_zero_6 : aeval (fun o : Option (Fin n) => o.elim (X none) ψ) W₂ = 0 := by
    have hcomp : ((fun o : Option (Fin n) => o.elim (X none) ψ) ∘ Option.map e) =
        fun o => o.elim (X none) fun o' => ψ (e o') := by
      funext o
      cases o <;> rfl
    rw [hW₂, aeval_rename, hcomp]
    exact h_w_le_truncation
  have heval : ∀ p : MvPolynomial (Option (Fin n)) K,
      (optionEquivLeft K (Fin n) p).eval₂ (aeval ψ).toRingHom (X none) =
        aeval (fun o : Option (Fin n) => o.elim (X none) ψ) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [optionEquivLeft_C]
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
    | mul_X p o hp =>
      rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
      cases o with
      | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
      | some j =>
        rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]
        exact congrArg _ (aeval_X ψ j)
  obtain ⟨m, hm, hdvd, bounded_integral_power_and_root⟩ := integral_element_has_monic_factor hind (hint.isIntegral (X none))
    ((heval W₂).trans h_aeval_zero_6)
  have h_degree_bound_16 : ∀ k ≤ m.natDegree, (m.coeff k).totalDegree + k ≤ E := by
    set m' := (optionEquivLeft K (Fin n)).symm m with hm'
    have total_degree_le_w2 : m'.totalDegree ≤ W₂.totalDegree := by
      obtain ⟨q, hq⟩ := hdvd
      have w2_eq : W₂ = m' * (optionEquivLeft K (Fin n)).symm q := by
        rw [hm', ← map_mul, ← hq, AlgEquiv.symm_apply_apply]
      have zero_character_bounded_denominator : (optionEquivLeft K (Fin n)).symm q ≠ 0 := fun h => w2_ne_zero (by rw [w2_eq, h, mul_zero])
      have hm0 : m' ≠ 0 := fun h => w2_ne_zero (by rw [w2_eq, h, zero_mul])
      rw [w2_eq, totalDegree_mul_of_isDomain hm0 zero_character_bounded_denominator]
      omega
    have hcoe : optionEquivLeft K (Fin n) m' = m := AlgEquiv.apply_symm_apply _ _
    intro k hk
    have logHeight_nat_bound := natDegree_optionEquivLeft K m'
    rw [hcoe] at logHeight_nat_bound
    have final_assembly_result : k ≤ m'.totalDegree := (hk.trans_eq logHeight_nat_bound).trans (degreeOf_le_totalDegree _ _)
    have := totalDegree_coeff_optionEquivLeft_add_le K (Fin n) m' k final_assembly_result
    rw [hcoe] at this
    omega
  obtain ⟨h, hh, hsum⟩ := nullstellensatz_core f ψ ℓ h_embed hℓ h_shifted_bdr m hm h_degree_bound_16 bounded_integral_power_and_root
  refine ⟨h, fun i => (hh i).trans (le_of_eq ?_), hsum⟩
  simp only [hE, auxiliary_natural_bound, Fintype.card_option]
  ring

end bounded_height_framework.option_elimination_reduction
