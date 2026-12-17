module

public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
open MvPolynomial

section Ideals

private theorem derivation_ideal_power_bound {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {J K : Ideal S} (hJK : ∀ a ∈ J, D a ∈ K) :
    ∀ n, ∀ a ∈ J ^ (n + 1), D a ∈ J ^ n * K := by
  intro n
  induction n with
  | zero => simpa using hJK
  | succ n ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun _ _ h₁ h₂ => ?_
    swap
    · rw [map_add]
      exact add_mem h₁ h₂
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem ?_ (Ideal.mul_mem_mul hc (hJK b hb))
    rw [pow_succ', mul_assoc]
    exact Ideal.mul_mem_mul hb (ih c hc)

end Ideals

variable {ι F : Type} [Field F]

private theorem derivation_chain_rule_mvpolynomial_bounded_complexity_framework {σ A : Type*} [Fintype σ] [CommRing A] [Algebra F A]
    (D : Derivation F A A) (φ : MvPolynomial σ ℤ →+* A) (Q : MvPolynomial σ ℤ) :
    D (φ Q) = ∑ o, φ (pderiv o Q) * D (φ (X o)) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p o hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, apply_ite φ, mul_comm, mul_left_comm]

private theorem dual_derivations_existence_bounded_complexity_framework [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) :
    ∃ D : ι → Derivation F (MvPolynomial ι F) (MvPolynomial ι F), ∀ i ∉ T, ∀ j ∉ T,
      eval x (D j (map (Int.castRingHom F) (ρ i))) = if i = j then 1 else 0 := by
  classical
  let M : Matrix {i // i ∉ T} {i // i ∉ T} F := fun i l => aeval x (pderiv (l : ι) (ρ i))
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hw0
    have boolean_component_weight := hx.2 (fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩) (fun l hl => by simp [hl])
      fun i hi => by
        have h₁ : ∀ l : {l // l ∈ T}, (if hl : (l : ι) ∈ T then 0 else w ⟨l, hl⟩) = 0 :=
          fun l => by simp [l.2]
        have h₂ : ∀ l : {l // l ∉ T}, (if hl : (l : ι) ∈ T then 0 else w ⟨l, hl⟩) = w l :=
          fun l => by simp [l.2]
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        have := congr_fun hw ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at this
        simp only [h₁, h₂, zero_mul, Finset.sum_const_zero, zero_add]
        simpa [mul_comm] using this
    funext l
    simpa [l.2] using congr_fun boolean_component_weight l.1
  refine ⟨fun j => if hj : j ∈ T then 0 else ∑ l : {i // i ∉ T}, M⁻¹ l ⟨j, hj⟩ • pderiv (l : ι),
    fun i hi j hj => ?_⟩
  have := congr_fun (congr_fun (Matrix.mul_nonsing_inv M hM) ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply] at this
  simp only [Matrix.one_apply, Subtype.mk.injEq] at this
  rw [← this]
  simp [hj, pderiv_map, M, aeval_def, algebraMap_int_eq, mul_comm]

private theorem kill_compl_coeff_map_bounded_complexity_framework {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial τ R) (r : σ →₀ ℕ) :
    (killCompl hf P).coeff r = P.coeff (r.mapDomain f) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [killCompl_monomial_eq_monomial_comapDomain_of_subset hf c hs, coeff_monomial,
        coeff_monomial]
      conv_rhs => rw [← s.mapDomain_comapDomain f hf hs]
      simp only [(Finsupp.mapDomain_injective hf).eq_iff]
    · have kernel_nonzero : s ≠ r.mapDomain f := by
        rintro rfl
        refine hs fun a ha => ?_
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
        exact ⟨b, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [kernel_nonzero]
  | add p q hp hq => simp [hp, hq]

private theorem kill_compl_pderiv_div_monomial {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial τ ℤ) (γ : τ →₀ ℕ) {o : τ}
    (ho : o ∉ Set.range f) :
    killCompl hf ((pderiv o P).divMonomial γ) =
      C ((γ o + 1 : ℕ) : ℤ) * killCompl hf (P.divMonomial (γ + Finsupp.single o 1)) := by
  ext r
  rw [coeff_C_mul, kill_compl_coeff_map_bounded_complexity_framework, kill_compl_coeff_map_bounded_complexity_framework, coeff_divMonomial, coeff_divMonomial,
    coeff_pderiv]
  simp [Finsupp.mapDomain_of_notMem_range _ _ ho, add_right_comm, mul_comm]

private theorem kill_compl_iterated_pderiv {σ τ : Type*} [DecidableEq τ] {f : σ → τ}
    (hf : Function.Injective f) (l : List τ) (hl : ∀ o ∈ l, o ∉ Set.range f)
    (P : MvPolynomial τ ℤ) :
    ∃ c : ℕ, c ≠ 0 ∧ killCompl hf (l.foldl (fun q o => pderiv o q) P) =
      C (c : ℤ) * killCompl hf (P.divMonomial (Multiset.toFinsupp (l : Multiset τ))) := by
  induction l generalizing P with
  | nil => exact ⟨1, one_ne_zero, by simp [divMonomial_zero]⟩
  | cons o l ih =>
    obtain ⟨c, hc, next_witness⟩ := ih (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) (pderiv o P)
    refine ⟨c * (Multiset.toFinsupp (l : Multiset τ) o + 1), by positivity, ?_⟩
    rw [List.foldl_cons, next_witness, kill_compl_pderiv_div_monomial hf _ _ (hl o List.mem_cons_self),
      ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, add_comm (Finsupp.single o 1), ← mul_assoc, ← C_mul]
    push_cast
    rfl

private theorem gheight_injective_reindex {σ τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : main_estimates_and_descent g P) (H : MvPolynomial σ ℤ) (e : (σ →₀ ℕ) → τ →₀ ℕ)
    (he : Function.Injective e) (hcoeff : ∀ r, H.coeff r = P.coeff (e r))
    (total_coeff_degree : ∀ r, (r.sum fun _ k => k) ≤ (e r).sum fun _ k => k) : main_estimates_and_descent g H := by
  have hsupp : ∀ r ∈ H.support, e r ∈ P.support := fun r hr => by
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hr
  refine ⟨Finset.sup_le fun r hr => (total_coeff_degree r).trans ((le_totalDegree (hsupp r hr)).trans hP.1), ?_⟩
  calc ∑ r ∈ H.support, (H.coeff r).natAbs
      = ∑ s ∈ H.support.map ⟨e, he⟩, (P.coeff s).natAbs := by simp [hcoeff]
    _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum_of_subset fun s hs => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hs
        exact hsupp r hr
    _ ≤ 2 ^ g := hP.2

private theorem monomial_in_ideal_power_bounded_complexity_framework {τ : Type*} [DecidableEq τ] {S : Set τ}
    (s : Multiset τ) (hs : ∀ o ∈ s, o ∈ S) :
    monomial (Multiset.toFinsupp s) (1 : ℤ) ∈ Ideal.span (X '' S) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons o s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      monomial_single_add, pow_one, Multiset.card_add, Multiset.card_singleton, add_comm,
      pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨o, hs o (by simp), rfl⟩)
      (ih fun o' ho' => hs o' (by simp [ho']))

private theorem option_not_in_range_exists {T : Finset ι} {o : Option ι}
    (ho : o ∉ Set.range (Option.map (Subtype.val : T → ι))) : ∃ i ∉ T, o = some i := by
  rcases o with _ | i
  · exact absurd ⟨none, rfl⟩ ho
  · exact ⟨i, fun hi => ho ⟨some ⟨i, hi⟩, rfl⟩, rfl⟩

private noncomputable def complement_ideal (T : Finset ι) : Ideal (MvPolynomial (Option ι) ℤ) :=
  Ideal.span (X '' (Set.range (Option.map (Subtype.val : T → ι)))ᶜ)

open scoped Classical in
private noncomputable def finsupp_filter_outside (T : Finset ι) (s : Option ι →₀ ℕ) : Option ι →₀ ℕ :=
  s.filter (· ∉ Set.range (Option.map (Subtype.val : T → ι)))

open scoped Classical in
private noncomputable def finsupp_filter_inside (T : Finset ι) (s : Option ι →₀ ℕ) : Option ι →₀ ℕ :=
  s.filter (· ∈ Set.range (Option.map (Subtype.val : T → ι)))

private theorem finsupp_split_sum (T : Finset ι) (s : Option ι →₀ ℕ) :
    finsupp_filter_inside T s + finsupp_filter_outside T s = s := by
  classical
  exact Finsupp.filter_add_filter_not s _

private theorem finsupp_inside_support_subset (T : Finset ι) (s : Option ι →₀ ℕ) :
    ↑(finsupp_filter_inside T s).support ⊆ Set.range (Option.map (Subtype.val : T → ι)) := fun _ ho => by
  classical
  exact (Finset.mem_filter.mp ho).2

private theorem finsupp_outside_not_in_range {T : Finset ι} {s : Option ι →₀ ℕ}
    {o : Option ι} (ho : o ∈ Finsupp.toMultiset (finsupp_filter_outside T s)) :
    o ∉ Set.range (Option.map (Subtype.val : T → ι)) := by
  classical
  rw [Finsupp.mem_toMultiset] at ho
  exact (Finset.mem_filter.mp ho).2

private theorem pderiv_preserves_ideal {T : Finset ι} {o : Option ι}
    (ho : o ∈ Set.range (Option.map (Subtype.val : T → ι))) {a : MvPolynomial (Option ι) ℤ}
    (ha : a ∈ complement_ideal T) : pderiv o a ∈ complement_ideal T := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨o', ho', rfl⟩ := hb
    rw [pderiv_X_of_ne]
    · exact zero_mem _
    rintro rfl
    exact ho' ho
  | zero => simp
  | add b c _ _ hb hc =>
    rw [map_add]
    exact add_mem hb hc
  | smul r b hb ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hb)

variable (F) in
private noncomputable def ring_hom_eval_substitution [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (h : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ →+* MvPolynomial ι F :=
  (map (Int.castRingHom F)).comp
    (aeval fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i).toRingHom

private theorem ring_hom_maps_ideal_power_to_ker_power [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hρ : ∀ i ∉ T, aeval x (ρ i) = 0) (h : MvPolynomial ι ℤ)
    {Q : MvPolynomial (Option ι) ℤ} {k : ℕ} (hQ : Q ∈ complement_ideal T ^ k) :
    ring_hom_eval_substitution F T ρ h Q ∈ RingHom.ker (eval x) ^ k := by
  have hle : (complement_ideal T).map (ring_hom_eval_substitution F T ρ h) ≤ RingHom.ker (eval x) := by
    rw [Ideal.map_le_iff_le_comap, complement_ideal, Ideal.span_le]
    rintro _ ⟨o, ho, rfl⟩
    obtain ⟨i, hi, rfl⟩ := option_not_in_range_exists ho
    simpa [ring_hom_eval_substitution, hi, aeval_def, algebraMap_int_eq] using hρ i hi
  refine Ideal.pow_right_mono hle k ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hQ

private theorem eval_ring_hom_formula_bounded_complexity_framework [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hρ : ∀ i ∉ T, aeval x (ρ i) = 0) (h : MvPolynomial ι ℤ)
    (Q : MvPolynomial (Option ι) ℤ) :
    eval x (ring_hom_eval_substitution F T ρ h Q) = aeval (fun o : Option T => o.elim (aeval x h) fun t => x t)
      (killCompl (Option.map_injective Subtype.val_injective) Q) := by
  have hf : Function.Injective (Option.map (Subtype.val : T → ι)) :=
    Option.map_injective Subtype.val_injective
  suffices (eval x).comp (ring_hom_eval_substitution F T ρ h) =
      (aeval fun o : Option T => o.elim (aeval x h) fun t => x t).toRingHom.comp
        (killCompl hf).toRingHom from congr($this Q)
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun o => ?_
  · simp
  rcases o with _ | i
  · have := killCompl_rename_app hf (X none : MvPolynomial (Option T) ℤ)
    simp only [rename_X, Option.map_none] at this
    simp [ring_hom_eval_substitution, this, aeval_def, algebraMap_int_eq]
  · by_cases hi : i ∈ T
    · have := killCompl_rename_app hf (X (some ⟨i, hi⟩) : MvPolynomial (Option T) ℤ)
      simp only [rename_X, Option.map_some] at this
      simp [ring_hom_eval_substitution, hi, this]
    · have : killCompl hf (X (some i) : MvPolynomial (Option ι) ℤ) = 0 := by
        refine killCompl_monomial_eq_zero_of_notMem_range hf 1 (a := some i) (by simp) ?_
        rintro ⟨_ | ⟨t, ht⟩, hto⟩
        · cases hto
        · cases hto
          exact hi ht
      simpa [ring_hom_eval_substitution, hi, this, aeval_def, algebraMap_int_eq] using hρ i hi

private theorem iterated_pderiv_kills_evaluation [Finite ι] [DecidableEq ι] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} (hρ : ∀ i ∉ T, aeval x (ρ i) = 0)
    (h : MvPolynomial ι ℤ) {D : ι → Derivation F (MvPolynomial ι F) (MvPolynomial ι F)}
    (hD : ∀ i ∉ T, ∀ j ∉ T,
      eval x (D j (map (Int.castRingHom F) (ρ i))) = if i = j then 1 else 0)
    (l : List (Option ι)) (hl : ∀ o ∈ l, o ∉ Set.range (Option.map (Subtype.val : T → ι)))
    (Q : MvPolynomial (Option ι) ℤ) (hQ : Q ∈ complement_ideal T ^ l.length)
    (hQx : ring_hom_eval_substitution F T ρ h Q ∈ RingHom.ker (eval x) ^ (l.length + 1)) :
    aeval (fun o : Option T => o.elim (aeval x h) fun t => x t)
      (killCompl (Option.map_injective Subtype.val_injective)
        (l.foldl (fun q o => pderiv o q) Q)) = 0 := by
  have := Fintype.ofFinite ι
  induction l generalizing Q with
  | nil =>
    rw [List.foldl_nil, ← eval_ring_hom_formula_bounded_complexity_framework hρ]
    simpa using hQx
  | cons o l ih =>
    obtain ⟨j, hj, rfl⟩ := option_not_in_range_exists (hl o List.mem_cons_self)
    rw [List.length_cons] at hQ hQx
    refine ih (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) _ ?_ ?_
    · simpa using derivation_ideal_power_bound (pderiv (some j)) (K := ⊤)
        (fun _ _ => Submodule.mem_top) _ _ hQ
    set Φ := ring_hom_eval_substitution F T ρ h
    have h_diff_on_aeval := derivation_ideal_power_bound (D j) (K := ⊤) (fun _ _ => Submodule.mem_top) _ _ hQx
    rw [Ideal.mul_top, derivation_chain_rule_mvpolynomial_bounded_complexity_framework] at h_diff_on_aeval
    have key : Φ (pderiv (some j) Q) = ∑ o', Φ (pderiv o' Q) * D j (Φ (X o')) -
        ∑ o', Φ (pderiv o' Q) * (D j (Φ (X o')) - if o' = some j then 1 else 0) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [key]
    refine sub_mem h_diff_on_aeval (Ideal.sum_mem _ fun o' _ => ?_)
    by_cases ho' : o' ∈ Set.range (Option.map (Subtype.val : T → ι))
    · refine Ideal.mul_mem_right _ _ (ring_hom_maps_ideal_power_to_ker_power hρ h ?_)
      rw [pow_succ]
      exact derivation_ideal_power_bound _ (fun _ ha => pderiv_preserves_ideal ho' ha) _ _ hQ
    obtain ⟨i, hi, rfl⟩ := option_not_in_range_exists ho'
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ring_hom_maps_ideal_power_to_ker_power hρ h ?_) ?_
    · simpa using derivation_ideal_power_bound (pderiv (some i)) (K := ⊤)
        (fun _ _ => Submodule.mem_top) _ _ hQ
    rw [RingHom.mem_ker, map_sub]
    simp [Φ, ring_hom_eval_substitution, hi, hD i hi j hj]

theorem evaluation_complexity_bound_bounded_complexity_framework_2 : evaluation_complexity_bound_bounded_complexity_framework_3 := by
  intro ι F _ _ _ _ T ρ x h g hx hW
  obtain ⟨W, h_w_nonneg, h_bound_53, hWx⟩ := hW
  obtain ⟨D, hD⟩ := dual_derivations_existence_bounded_complexity_framework T ρ x hx
  have hf : Function.Injective (Option.map (Subtype.val : T → ι)) :=
    Option.map_injective Subtype.val_injective
  obtain ⟨s₀, hs₀, exists_orthogonal_nilpotent_element⟩ := W.support.exists_min_image
    (fun s => Multiset.card (Finsupp.toMultiset (finsupp_filter_outside T s)))
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h_w_nonneg))
  set l := (Finsupp.toMultiset (finsupp_filter_outside T s₀)).toList
  have hl : ∀ o ∈ l, o ∉ Set.range (Option.map (Subtype.val : T → ι)) :=
    fun o ho => finsupp_outside_not_in_range (Multiset.mem_toList.mp ho)
  have prod_pow_in_set : W ∈ complement_ideal T ^ l.length := by
    rw [Multiset.length_toList, W.as_sum]
    refine Ideal.sum_mem _ fun s hs => ?_
    rw [← finsupp_split_sum T s, ← mul_one (W.coeff _), ← monomial_mul_monomial]
    refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (exists_orthogonal_nilpotent_element s hs) ?_)
    have := monomial_in_ideal_power_bounded_complexity_framework (S := (Set.range (Option.map (Subtype.val : T → ι)))ᶜ)
      (Finsupp.toMultiset (finsupp_filter_outside T s)) fun _ => finsupp_outside_not_in_range
    rwa [Finsupp.toMultiset_toFinsupp] at this
  have h_eval_sub_zero : ring_hom_eval_substitution F T ρ h W = 0 := by
    have : (aeval fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W = 0 := by
      convert hWx using 3 <;>
        exact Algebra.algebra_ext _ _ fun r => by rw [eq_intCast, eq_intCast]
    simp only [ring_hom_eval_substitution, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this,
      map_zero]
  have h_homogeneous_in_set := iterated_pderiv_kills_evaluation hx.1 h hD l hl W prod_pow_in_set
    (by rw [h_eval_sub_zero]; exact zero_mem _)
  obtain ⟨c, hc, s_comp_c_eq⟩ := kill_compl_iterated_pderiv hf l hl W
  rw [s_comp_c_eq, map_mul, aeval_C, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp] at h_homogeneous_in_set
  unfold bounded_dependence_with_constant has_small_degree_annihilator
  refine ⟨killCompl hf (W.divMonomial (finsupp_filter_outside T s₀)), fun h0 => ?_, ?_, by simpa [hc] using h_homogeneous_in_set⟩
  · have := congr_arg (fun P : MvPolynomial (Option T) ℤ =>
      P.coeff ((finsupp_filter_inside T s₀).comapDomain _ hf.injOn)) h0
    simp only [kill_compl_coeff_map_bounded_complexity_framework, coeff_divMonomial,
      Finsupp.mapDomain_comapDomain _ hf _ (finsupp_inside_support_subset T s₀), add_comm (finsupp_filter_outside T s₀),
      finsupp_split_sum] at this
    exact mem_support_iff.mp hs₀ (by simpa using this)
  refine gheight_injective_reindex h_bound_53 _ (fun r => finsupp_filter_outside T s₀ + r.mapDomain _)
    (fun r₁ r₂ hr => Finsupp.mapDomain_injective hf (add_left_cancel hr))
    (fun r => by rw [kill_compl_coeff_map_bounded_complexity_framework, coeff_divMonomial]) fun r => ?_
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  exact Nat.le_add_left _ _

end bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
