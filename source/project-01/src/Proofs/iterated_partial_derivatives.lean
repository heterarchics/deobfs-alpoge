module
public import Proofs.algebraic_independence_bounding_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure.iterated_pderiv_height
open MvPolynomial

section iterated_pderiv_height
variable {σ R : Type} [CommRing R]

theorem pderiv_commute_iterated_pderiv_height (i j : σ) (P : MvPolynomial σ R) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
    rw [add_right_comm m]
    ring

def iterated_pderiv_list (ℓ : List σ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ℓ.foldr (fun i Q => pderiv i Q) P

@[simp] theorem iterated_pderiv_nil (P : MvPolynomial σ R) : iterated_pderiv_list [] P = P := rfl

@[simp] theorem iterated_pderiv_cons (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    iterated_pderiv_list (i :: ℓ) P = pderiv i (iterated_pderiv_list ℓ P) := rfl

theorem iterated_pderiv_append_singleton (ℓ : List σ) (i : σ) (P : MvPolynomial σ R) :
    iterated_pderiv_list (ℓ ++ [i]) P = iterated_pderiv_list ℓ (pderiv i P) := by
  simp [iterated_pderiv_list, List.foldr_append]

theorem iterated_pderiv_zero (ℓ : List σ) : iterated_pderiv_list ℓ (0 : MvPolynomial σ R) = 0 := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [iterated_pderiv_cons, ih, map_zero]

theorem pderiv_commute_evalList (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    pderiv i (iterated_pderiv_list ℓ P) = iterated_pderiv_list ℓ (pderiv i P) := by
  induction ℓ with
  | nil => rfl
  | cons j ℓ ih => rw [iterated_pderiv_cons, iterated_pderiv_cons, pderiv_commute_iterated_pderiv_height, ih]

theorem finsupp_single_le_sum_iterated_pderiv_height (m : σ →₀ ℕ) (s : σ) : m s ≤ m.sum fun _ e => e := by
  classical
  by_cases hs : s ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact Nat.zero_le _

theorem finsupp_add_single_sum_iterated_pderiv_height (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem pderiv_support_coeff_nonzero_iterated_pderiv_height {i : σ} {P : MvPolynomial σ R}
    {n : σ →₀ ℕ} (hn : n ∈ (pderiv i P).support) : P.coeff (n + Finsupp.single i 1) ≠ 0 := by
  intro h0
  rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hn
  exact hn rfl

theorem pderiv_total_degree_bound_pderiv_degree_vanishing {i : σ} {P : MvPolynomial σ R} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have key : ∀ n ∈ (pderiv i P).support, (n.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro n hn
    have := le_totalDegree (mem_support_iff.2 (pderiv_support_coeff_nonzero_iterated_pderiv_height hn))
    rwa [finsupp_add_single_sum_iterated_pderiv_height] at this
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have h1 := key n hn
  have : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun m hm => Nat.le_sub_one_of_lt (key m hm)
  omega

theorem evalList_totalDegree_bound (ℓ : List σ) (P : MvPolynomial σ R) :
    iterated_pderiv_list ℓ P = 0 ∨ (iterated_pderiv_list ℓ P).totalDegree + ℓ.length ≤ P.totalDegree := by
  induction ℓ with
  | nil => exact Or.inr (by simp)
  | cons i ℓ ih =>
    rw [iterated_pderiv_cons, List.length_cons]
    by_cases h : pderiv i (iterated_pderiv_list ℓ P) = 0
    · exact Or.inl h
    · rcases ih with h0 | ih
      · rw [h0, map_zero] at h
        exact absurd rfl h
      · have := pderiv_total_degree_bound_pderiv_degree_vanishing h
        exact Or.inr (by omega)

theorem evalList_nonzero_length_le_totalDegree {ℓ : List σ} {P : MvPolynomial σ R}
    (h : iterated_pderiv_list ℓ P ≠ 0) : ℓ.length ≤ P.totalDegree := by
  have := (evalList_totalDegree_bound ℓ P).resolve_left h
  omega

theorem evalList_totalDegree_le (ℓ : List σ) (P : MvPolynomial σ R) :
    (iterated_pderiv_list ℓ P).totalDegree ≤ P.totalDegree := by
  rcases evalList_totalDegree_bound ℓ P with h | h
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · omega

theorem pderiv_zero_outside_vars {τ : Type} {f : σ → τ} {k : τ} (hk : ∀ s, f s ≠ k)
    (P : MvPolynomial σ R) : pderiv k (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f P h)
  exact hk s hs

theorem exists_evalList_free_of_vars {γ : Type} {P : MvPolynomial (γ ⊕ σ) R} (hP : P ≠ 0) :
    ∃ ℓ : List σ, iterated_pderiv_list (ℓ.map Sum.inr) P ≠ 0 ∧
      ∀ s, pderiv (Sum.inr s) (iterated_pderiv_list (ℓ.map Sum.inr) P) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ s, pderiv (Sum.inr s) P ≠ 0
  · obtain ⟨s, hs⟩ := hd
    obtain ⟨ℓ, h1, h2⟩ := ih _ (hn ▸ pderiv_total_degree_bound_pderiv_degree_vanishing hs) hs rfl
    refine ⟨ℓ ++ [s], ?_, ?_⟩ <;>
      simpa only [List.map_append, List.map_cons, List.map_nil, iterated_pderiv_append_singleton]
  · simp only [not_exists, not_not] at hd
    exact ⟨[], hP, hd⟩

end iterated_pderiv_height

section CharZero
variable {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem pderiv_ne_zero_of_mem_vars {i : σ} {P : MvPolynomial σ R} (h : i ∈ P.vars) :
    pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support i).1 h
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  intro h0
  have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by simp [h0]
  rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hmi)] at h2
  rcases mul_eq_zero.1 h2 with h1 | h1
  · exact mem_support_iff.1 hm h1
  · exact Nat.cast_add_one_ne_zero _ h1

theorem exists_evalList_const {P : MvPolynomial σ R} (hP : P ≠ 0) :
    ∃ (ℓ : List σ) (a : R), a ≠ 0 ∧ iterated_pderiv_list ℓ P = C a := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ i, pderiv i P ≠ 0
  · obtain ⟨i, hi⟩ := hd
    obtain ⟨ℓ, a, ha, hℓ⟩ := ih _ (hn ▸ pderiv_total_degree_bound_pderiv_degree_vanishing hi) hi rfl
    exact ⟨ℓ ++ [i], a, ha, by rw [iterated_pderiv_append_singleton, hℓ]⟩
  · simp only [not_exists, not_not] at hd
    have h0 : P.totalDegree = 0 := (totalDegree_eq_zero_iff (p := P)).2 fun m hm x => by
      by_contra hx
      exact pderiv_ne_zero_of_mem_vars
        ((mem_vars_iff_mem_support x).2 ⟨m, hm, Finsupp.mem_support_iff.2 hx⟩) (hd x)
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    refine ⟨[], P.coeff 0, fun h1 => hP ?_, h0⟩
    rw [h0, h1, map_zero]

end CharZero

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

def sum_nat_abs_coeffs_height_bounds_transfer (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem bounded_iff_degree_and_coeff_sum {g : ℕ} {P : MvPolynomial σ ℤ} :
    bounded_height_number_field_conditions g P ↔ P.totalDegree ≤ g ∧ sum_nat_abs_coeffs_height_bounds_transfer P ≤ 2 ^ g := Iff.rfl

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := by
  simp [bounded_height_number_field_conditions]

theorem maxCoeffNatAbs_pderiv_le (i : σ) (P : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (pderiv i P) ≤ P.totalDegree * sum_nat_abs_coeffs_height_bounds_transfer P := by
  classical
  have hc := fun n (hn : n ∈ (pderiv i P).support) => pderiv_support_coeff_nonzero_iterated_pderiv_height hn
  calc sum_nat_abs_coeffs_height_bounds_transfer (pderiv i P)
      ≤ ∑ n ∈ (pderiv i P).support, P.totalDegree * (P.coeff (n + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        refine Nat.mul_le_mul_right _ ?_
        have h1 : ((n i : ℤ) + 1).natAbs = n i + 1 := by omega
        have h2 := le_totalDegree (mem_support_iff.2 (hc n hn))
        have h3 := finsupp_single_le_sum_iterated_pderiv_height n i
        rw [finsupp_add_single_sum_iterated_pderiv_height] at h2
        omega
    _ = P.totalDegree * ∑ n ∈ (pderiv i P).support, (P.coeff (n + Finsupp.single i 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ P.totalDegree * sum_nat_abs_coeffs_height_bounds_transfer P := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun m => (P.coeff m).natAbs)
          (g := fun n => n + Finsupp.single i 1) fun x _ y _ h => add_right_cancel h]
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        exact mem_support_iff.2 (hc n hn)

theorem iterated_derivative_height_bound_iterated_pderiv_height {g d : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (hd : P.totalDegree ≤ d) (ℓ : List σ) : bounded_height_number_field_conditions (g + d * ℓ.length) (iterated_pderiv_list ℓ P) := by
  have key : sum_nat_abs_coeffs_height_bounds_transfer (iterated_pderiv_list ℓ P) ≤ d ^ ℓ.length * sum_nat_abs_coeffs_height_bounds_transfer P := by
    induction ℓ with
    | nil => simp
    | cons i ℓ ih =>
      calc sum_nat_abs_coeffs_height_bounds_transfer (iterated_pderiv_list (i :: ℓ) P)
          ≤ (iterated_pderiv_list ℓ P).totalDegree * sum_nat_abs_coeffs_height_bounds_transfer (iterated_pderiv_list ℓ P) := maxCoeffNatAbs_pderiv_le _ _
        _ ≤ d * (d ^ ℓ.length * sum_nat_abs_coeffs_height_bounds_transfer P) :=
          Nat.mul_le_mul ((evalList_totalDegree_le ℓ P).trans hd) ih
        _ = d ^ (i :: ℓ).length * sum_nat_abs_coeffs_height_bounds_transfer P := by rw [List.length_cons, pow_succ]; ring
  refine ⟨(evalList_totalDegree_le ℓ P).trans (hP.1.trans (Nat.le_add_right _ _)), ?_⟩
  calc sum_nat_abs_coeffs_height_bounds_transfer (iterated_pderiv_list ℓ P) ≤ d ^ ℓ.length * 2 ^ g := key.trans (Nat.mul_le_mul_left _ hP.2)
    _ ≤ (2 ^ d) ^ ℓ.length * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (g + d * ℓ.length) := by rw [← pow_mul, ← pow_add, add_comm]

theorem height_rename_injective_iterated_pderiv_height {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (rename f P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  classical
  unfold sum_nat_abs_coeffs_height_bounds_transfer
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simp only [coeff_rename_mapDomain f hf]

theorem total_degree_rename_injective {τ : Type} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le f P) (Finset.sup_le fun m hm => ?_)
  have hm' : Finsupp.mapDomain f m ∈ (rename f P).support := by
    rw [support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have h := le_totalDegree hm'
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h

theorem height_bounded_rename_iff {τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} : bounded_height_number_field_conditions g (rename f P) ↔ bounded_height_number_field_conditions g P := by
  rw [bounded_iff_degree_and_coeff_sum, bounded_iff_degree_and_coeff_sum, height_rename_injective_iterated_pderiv_height hf, total_degree_rename_injective hf]

theorem mvpoly_coeff_sum_triangle (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  unfold sum_nat_abs_coeffs_height_bounds_transfer
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero]]

theorem l1_norm_sum_triangle_inequality {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (f i) :=
  Finset.le_sum_of_subadditive sum_nat_abs_coeffs_height_bounds_transfer (by simp [sum_nat_abs_coeffs_height_bounds_transfer]) mvpoly_coeff_sum_triangle s f

theorem height_monomial_one (m : σ →₀ ℕ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial m (1 : ℤ)) = 1 := by
  classical
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, coeff_monomial]

end approximation_condition_weighted_triple_approximation

section Evaluation
variable {γ σ F : Type} [Field F]

theorem aeval_commutes_with_pderiv_algebraic_independence_bounding (c : γ → F) (s : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) P) =
      pderiv s (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]

theorem aeval_commutes_iterated_derivative (c : γ → F) (ℓ : List σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (iterated_pderiv_list (ℓ.map Sum.inr) P) =
      iterated_pderiv_list ℓ (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  induction ℓ with
  | nil => rfl
  | cons s ℓ ih => rw [List.map_cons, iterated_pderiv_cons, aeval_commutes_with_pderiv_algebraic_independence_bounding, ih, iterated_pderiv_cons]

theorem aeval_aeval_compose_iterated_pderiv_height (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p q h =>
    rw [map_mul, map_mul, h, map_mul, aeval_X, aeval_X]
    cases q <;> simp

end Evaluation

theorem existence_delta_D_K {ι R F : Type} [CommRing R] [Field F] [Algebra R F] {T : Finset ι}
    {P : MvPolynomial ι R} {x : ι → F} (hT : ∀ l ∉ T, pderiv l P = 0) (h0 : aeval x P = 0)
    {ℓ : List ι} (hℓ : aeval x (iterated_pderiv_list ℓ P) ≠ 0) :
    ∃ (mirror_pair_fn : List ι) (j : ι), j ∈ T ∧ (∀ l ∉ T, pderiv l (iterated_pderiv_list mirror_pair_fn P) = 0) ∧
      aeval x (iterated_pderiv_list mirror_pair_fn P) = 0 ∧ aeval x (pderiv j (iterated_pderiv_list mirror_pair_fn P)) ≠ 0 := by
  induction ℓ with
  | nil => exact absurd h0 hℓ
  | cons a ℓ ih =>
    have hT' : ∀ l ∉ T, pderiv l (iterated_pderiv_list ℓ P) = 0 := fun l hl => by
      rw [pderiv_commute_evalList, hT l hl, iterated_pderiv_zero]
    by_cases h : aeval x (iterated_pderiv_list ℓ P) = 0
    · refine ⟨ℓ, a, ?_, hT', h, hℓ⟩
      by_contra ha
      rw [iterated_pderiv_cons, hT' a ha, map_zero] at hℓ
      exact hℓ rfl
    · exact ih h

theorem erase_update {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F] {T : Finset ι} {ρ : ι → MvPolynomial ι R} {x : ι → F} (h : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x)
    {j : ι} (hj : j ∈ T) {Q : MvPolynomial ι R} (hT : ∀ l ∉ T, pderiv l Q = 0)
    (h0 : aeval x Q = 0) (h1 : aeval x (pderiv j Q) ≠ 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j) (Function.update ρ j Q) x := by
  refine ⟨fun i hi => ?_, fun v ratio_le_sum_cross hsum => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rwa [Function.update_self]
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h_mem_subring => hi (Finset.mem_erase.2 ⟨hij, h_mem_subring⟩)
  have h_j_bound_2 : v j = 0 := by
    have := hsum j (Finset.notMem_erase j T)
    rw [Function.update_self, Finset.sum_eq_single j] at this
    · exact (mul_eq_zero.1 this).resolve_right h1
    · intro l _ hl
      by_cases h_u_exists : l ∈ T
      · rw [ratio_le_sum_cross l (Finset.mem_erase.2 ⟨hl, h_u_exists⟩), zero_mul]
      · rw [hT l h_u_exists, map_zero, mul_zero]
    · exact fun hj' => absurd (Finset.mem_univ j) hj'
  refine h.2 v (fun l hl => ?_) fun i hi => ?_
  · by_cases hl' : l = j
    · rw [hl', h_j_bound_2]
    · exact ratio_le_sum_cross l (Finset.mem_erase.2 ⟨hl', hl⟩)
  · have hij : i ≠ j := fun e => hi (e ▸ hj)
    have := hsum i fun hi' => hi (Finset.mem_of_mem_erase hi')
    rwa [Function.update_of_ne hij] at this

theorem disjSum_2 {γ κ F : Type} [Fintype γ] [Fintype κ] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : jacobian_nondegeneracy_algebraic_independence_bounding U H c) (d : κ → F) :
    jacobian_nondegeneracy_algebraic_independence_bounding (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) fun _ => 0)
      (Sum.elim c d) := by
  classical
  have coord_i_le_k_sq : ∀ v : γ ⊕ κ → F, (∀ l ∈ U.disjSum Finset.univ, v l = 0) → ∀ k, v (Sum.inr k) = 0 :=
    fun v ratio_le_sum_cross k => ratio_le_sum_cross _ (Finset.inr_mem_disjSum.2 (Finset.mem_univ k))
  refine ⟨?_, fun v ratio_le_sum_cross hsum => ?_⟩
  · rintro (j | k) hj
    · simp only [Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact h.1 j fun hj' => hj (Finset.inl_mem_disjSum.2 hj')
    · exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ k)) hj
  have hw : (fun j => v (Sum.inl j)) = 0 := by
    refine h.2 _ (fun l hl => ratio_le_sum_cross _ (Finset.inl_mem_disjSum.2 hl)) fun i hi => ?_
    have := hsum (Sum.inl i) fun hi' => hi (Finset.inl_mem_disjSum.1 hi')
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, pderiv_rename Sum.inl_injective,
      aeval_rename, Sum.elim_comp_inl, coord_i_le_k_sq v ratio_le_sum_cross, zero_mul, Finset.sum_const_zero,
      add_zero] using this
  funext l
  rcases l with l | k
  · exact congrFun hw l
  · exact coord_i_le_k_sq v ratio_le_sum_cross k


end bounded_height_framework_2.V.primcodable_structure.iterated_pderiv_height
