import Mathlib
import Background.ideal_order_maximal_power
import Background.iterated_derivation_apply
import Background.weighted_derivation_congruence

namespace ideal_sheaf_smooth_resolution

open IsLocalRing

def multi_indices_sum_r (h r : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range (r + 1)).filter fun β => ∑ i, β i = r

theorem mem_multi_indices_iff_sum {h r : ℕ} (β : Fin h → ℕ) :
    β ∈ multi_indices_sum_r h r ↔ ∑ i, β i = r := by
  simp only [multi_indices_sum_r, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hβ => hβ.2
  · intro hs
    refine ⟨fun i => ?_, hs⟩
    have h1 : β i ≤ r := by
      rw [← hs]
      exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem factorial_nonzero_in_residue_field {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (n : ℕ) :
    ((Nat.factorial n : ℕ) : IsLocalRing.ResidueField R) ≠ 0 := by
  have hu : IsUnit ((Nat.factorial n : ℕ) : R) :=
    hunit _ (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h2 := hu.map (IsLocalRing.residue R)
  rw [map_natCast] at h2
  exact h2.ne_zero

theorem product_factorials_nonzero_in_residue_field {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) {h : ℕ} (β : Fin h → ℕ) :
    (∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact factorial_nonzero_in_residue_field hunit (β i)

private theorem derivation_power_ideal_step {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_d_mul_d_inv : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (r : ℕ) :
    ∀ f : R, f ∈ IsLocalRing.maximalIdeal R ^ r →
      (∀ β : Fin h → ℕ, (∑ i, β i = r) → iterated_derivation_apply_ideal_sheaf_smooth_resolution D β f ∈ IsLocalRing.maximalIdeal R) →
      f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
  induction r with
  | zero =>
    intro f _ hβ
    have h0 := hβ (fun _ => 0) (by simp)
    rw [iterated_derivation_const_zero_exponents_eq_id] at h0
    simpa using h0
  | succ r ih =>
    intro f hf hβ
    have key : ∀ i, D i f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
      intro i
      refine ih (D i f) ?_ ?_
      · have h1 := iterated_derivation_power_bound D (IsLocalRing.maximalIdeal R) (r + 1) hf
          (kronecker_delta_vec i)
        rw [derivation_pow_apply_delta, kronecker_delta_vec_sum_eq_one] at h1
        simpa using h1
      · intro β hβ'
        have hsum : ∑ j, (β + kronecker_delta_vec i) j = r + 1 := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, hβ', kronecker_delta_vec_sum_eq_one]
        have h2 := hβ (β + kronecker_delta_vec i) hsum
        rwa [derivation_pow_add_delta_recurse D h_d_mul_d_inv β i f] at h2
    have hfx : f ∈ Ideal.span (Set.range x) ^ (r + 1) := by rw [hx]; exact hf
    have hdx : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
      intro i; rw [hx]; exact key i
    have hres := weighted_derivation_power_r_membership k x D hD (hunit (r + 1) (by omega)) hfx hdx
    rw [hx] at hres
    exact hres

theorem derivation_power_ideal_iff {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_d_mul_d_inv : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    (r : ℕ) {f : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r) :
    f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) ↔
      ∀ β ∈ multi_indices_sum_r h r, iterated_derivation_apply_ideal_sheaf_smooth_resolution D β f ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro bilinear_form_sub_left β hβ
    have hβ' : ∑ i, β i = r := (mem_multi_indices_iff_sum β).mp hβ
    have hm := iterated_derivation_power_bound D (IsLocalRing.maximalIdeal R) (r + 1) bilinear_form_sub_left β
    rw [hβ'] at hm
    have hr1 : r + 1 - r = 1 := by omega
    rw [hr1, pow_one] at hm
    exact hm
  · intro cubic_diophantine_bound_for_helper_fn
    exact derivation_power_ideal_step x D hx hD h_d_mul_d_inv hunit r f hf
      (fun β hb => cubic_diophantine_bound_for_helper_fn β ((mem_multi_indices_iff_sum β).mpr hb))

noncomputable def symbol {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
    {h : ℕ} (D : Fin h → Derivation k R R) (r : ℕ) (f : R) :
    MvPolynomial (Fin h) (IsLocalRing.ResidueField R) :=
  ∑ β ∈ multi_indices_sum_r h r,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
      ((∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R))⁻¹ *
        IsLocalRing.residue R (iterated_derivation_apply_ideal_sheaf_smooth_resolution D β f))

theorem order_eq_degree {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ} {f : R}
    (h1 : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (h2 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1)) :
    element_order f = (r : ℕ∞) := by
  have h3 : (r : ℕ∞) ≤ element_order f := (element_order_le_iff_mem_pow f r).mpr h1
  have h4 : ¬ (((r + 1 : ℕ) : ℕ∞) ≤ element_order f) := fun hc =>
    h2 ((element_order_le_iff_mem_pow f (r + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : r ≤ m := by exact_mod_cast h3
  have hlt : m < r + 1 := by exact_mod_cast h4
  have mem_map_witness : m = r := by omega
  exact_mod_cast mem_map_witness

private theorem ideal_order_eq_degree {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    {I : Ideal R} (h1 : I ≤ IsLocalRing.maximalIdeal R ^ n)
    (h2 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (n + 1)) : ideal_order I = (n : ℕ∞) := by
  have h3 : (n : ℕ∞) ≤ ideal_order I := (ideal_order_le_iff_contained I n).mpr h1
  have h4 : ¬ (((n + 1 : ℕ) : ℕ∞) ≤ ideal_order I) := fun hc =>
    h2 ((ideal_order_le_iff_contained I (n + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : n ≤ m := by exact_mod_cast h3
  have hlt : m < n + 1 := by exact_mod_cast h4
  have mem_map_witness : m = n := by omega
  exact_mod_cast mem_map_witness

private theorem nonzero_has_nontrivial_order {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R} (hf : f ≠ 0) : element_order f ≠ ⊤ := by
  intro hfo
  refine hf ?_
  have h1 : ∀ n : ℕ, Ideal.span ({f} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n := by
    intro n
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine (element_order_le_iff_mem_pow f n).mp ?_
    rw [hfo]
    exact le_top
  have h2 : Ideal.span ({f} : Set R) = ⊥ :=
    (ideal_order_top_iff_bot_noetherian _).mp ((ideal_order_eq_top_iff _).mpr h1)
  have h3 : f ∈ Ideal.span ({f} : Set R) := Ideal.subset_span rfl
  rw [h2, Ideal.mem_bot] at h3
  exact h3

private def nat_base_expansion (N : ℕ) {h : ℕ} (β : Fin h → ℕ) : ℕ := ∑ i, β i * N ^ (i : ℕ)

private theorem nat_base_expansion_additive (N : ℕ) {h : ℕ} (β γ : Fin h → ℕ) :
    nat_base_expansion N (fun i => β i + γ i) = nat_base_expansion N β + nat_base_expansion N γ := by
  simp only [nat_base_expansion, add_mul]
  rw [Finset.sum_add_distrib]

private theorem nat_base_expansion_succ (N : ℕ) {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    nat_base_expansion N δ = δ 0 + (nat_base_expansion N fun i : Fin n => δ i.succ) * N := by
  simp only [nat_base_expansion]
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_assoc]

private theorem nat_base_expansion_injective (N : ℕ) (hN : 0 < N) : ∀ (h : ℕ) (β γ : Fin h → ℕ),
    (∀ i, β i < N) → (∀ i, γ i < N) → nat_base_expansion N β = nat_base_expansion N γ → β = γ := by
  intro h
  induction h with
  | zero =>
    intro β γ _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro β γ hβ hγ hsum
    rw [nat_base_expansion_succ N β, nat_base_expansion_succ N γ] at hsum
    have h0 : β 0 = γ 0 := by
      have infimum_related_value : (β 0 + (nat_base_expansion N fun i : Fin n => β i.succ) * N) % N
          = (γ 0 + (nat_base_expansion N fun i : Fin n => γ i.succ) * N) % N := by rw [hsum]
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hβ 0), Nat.mod_eq_of_lt (hγ 0)] at infimum_related_value
    rw [h0] at hsum
    have h1 : (nat_base_expansion N fun i : Fin n => β i.succ) = nat_base_expansion N fun i : Fin n => γ i.succ :=
      Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hsum)
    have h2 := ih _ _ (fun i => hβ i.succ) (fun i => hγ i.succ) h1
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · intro j
      exact congrFun h2 j

private theorem exists_min_base_expansion {h : ℕ} (P : (Fin h → ℕ) → Prop) (r N : ℕ)
    (hex : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧ P β) :
    ∃ β₀ : Fin h → ℕ, (∑ i, β₀ i = r) ∧ P β₀ ∧
      ∀ β : Fin h → ℕ, (∑ i, β i = r) → P β → nat_base_expansion N β₀ ≤ nat_base_expansion N β := by
  classical
  obtain ⟨β₁, hβ₁, hP₁⟩ := hex
  obtain ⟨β₀, hmem, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image
    ((multi_indices_sum_r h r).filter P) (nat_base_expansion N)
    ⟨β₁, Finset.mem_filter.mpr ⟨(mem_multi_indices_iff_sum β₁).mpr hβ₁, hP₁⟩⟩
  rw [Finset.mem_filter, mem_multi_indices_iff_sum] at hmem
  exact ⟨β₀, hmem.1, hmem.2, fun β hβ product_bound_pow =>
    exists_orthogonal_nilpotent_element β (Finset.mem_filter.mpr ⟨(mem_multi_indices_iff_sum β).mpr hβ, product_bound_pow⟩)⟩

private theorem sum_not_in_ideal_one_out {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*}
    [DecidableEq ι] (t : Finset ι) (F : ι → R) (a : ι) (ha : a ∈ t) (hFa : F a ∉ I)
    (h_prod_bound : ∀ b ∈ t, b ≠ a → F b ∈ I) : (∑ b ∈ t, F b) ∉ I := by
  intro hsum
  refine hFa ?_
  have h1 : (∑ b ∈ t.erase a, F b) ∈ I :=
    Ideal.sum_mem _ fun b hb => h_prod_bound b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 : F a + ∑ b ∈ t.erase a, F b = ∑ b ∈ t, F b := Finset.add_sum_erase t F ha
  have h3 := sub_mem hsum h1
  rw [← h2, add_sub_cancel_right] at h3
  exact h3

private theorem valuation_mul_not_too_high {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_d_mul_d_inv : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {r s : ℕ} {f g : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (bounded_integer_matrix_span : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1))
    (hg : g ∈ IsLocalRing.maximalIdeal R ^ s)
    (hng : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1)) :
    f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) := by
  have h_sum_exists : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧
      iterated_derivation_apply_ideal_sheaf_smooth_resolution D β f ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine bounded_integer_matrix_span ((derivation_power_ideal_iff x D hx hD h_d_mul_d_inv hunit r hf).mpr ?_)
    intro β hβ
    exact hcon β ((mem_multi_indices_iff_sum β).mp hβ)
  have lifting_existence : ∃ γ : Fin h → ℕ, (∑ i, γ i = s) ∧
      iterated_derivation_apply_ideal_sheaf_smooth_resolution D γ g ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine hng ((derivation_power_ideal_iff x D hx hD h_d_mul_d_inv hunit s hg).mpr ?_)
    intro γ hγ
    exact hcon γ ((mem_multi_indices_iff_sum γ).mp hγ)
  obtain ⟨β₀, min_base_expansion, h_beta_min, h_min_element⟩ := exists_min_base_expansion
    (fun β => iterated_derivation_apply_ideal_sheaf_smooth_resolution D β f ∉ IsLocalRing.maximalIdeal R) r (r + s + 1) h_sum_exists
  obtain ⟨γ₀, h_min_expansion, h_min_expansion_3, h_min_expansion_2⟩ := exists_min_base_expansion
    (fun γ => iterated_derivation_apply_ideal_sheaf_smooth_resolution D γ g ∉ IsLocalRing.maximalIdeal R) s (r + s + 1) lifting_existence
  obtain ⟨α, hα⟩ : ∃ α : Fin h → ℕ, ∀ i, α i = β₀ i + γ₀ i := ⟨_, fun _ => rfl⟩
  have sum_alpha_eq : ∑ i, α i = r + s := by
    have hc : ∑ i, α i = ∑ i, (β₀ i + γ₀ i) := Finset.sum_congr rfl fun i _ => hα i
    rw [hc, Finset.sum_add_distrib, min_base_expansion, h_min_expansion]
  have hbase : nat_base_expansion (r + s + 1) α
      = nat_base_expansion (r + s + 1) β₀ + nat_base_expansion (r + s + 1) γ₀ := by
    rw [← nat_base_expansion_additive]
    exact congrArg (nat_base_expansion (r + s + 1)) (funext hα)
  intro hmem
  have hfg : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  have v_le_bound_expr := (derivation_power_ideal_iff x D hx hD h_d_mul_d_inv hunit (r + s) hfg).mp hmem
    α ((mem_multi_indices_iff_sum α).mpr sum_alpha_eq)
  have hsub := iterated_derivation_leibniz_mod_ideal D (IsLocalRing.maximalIdeal R) r s α sum_alpha_eq hf hg
  have hT := sub_mem v_le_bound_expr hsub
  rw [sub_sub_cancel] at hT
  refine (sum_not_in_ideal_one_out _ _ β₀ ?_ ?_ ?_) hT
  · rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, min_base_expansion⟩
    have := hα i
    omega
  · have gamma_factorization : (fun i => α i - β₀ i) = γ₀ := by
      funext i
      have := hα i
      omega
    rw [gamma_factorization]
    have h_tensor_nonzero : (∏ i, (α i).choose (β₀ i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine (Nat.choose_pos ?_).ne'
      have := hα i
      omega
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (((hunit _ (Nat.one_le_iff_ne_zero.mpr h_tensor_nonzero)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_beta_min)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_min_expansion_3))
  · intro β h_bound_g2_j h_beta_2
    rw [Finset.mem_filter, Fintype.mem_piFinset] at h_bound_g2_j
    obtain ⟨obtain_pair, h_sa_bound⟩ := h_bound_g2_j
    have mod_range_le_2 : ∀ i, β i ≤ α i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (obtain_pair i))
    by_cases p_j_eq_two_false : iterated_derivation_apply_ideal_sheaf_smooth_resolution D β f ∈ IsLocalRing.maximalIdeal R
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ p_j_eq_two_false)
    · have base_expansion_le : nat_base_expansion (r + s + 1) β₀ ≤ nat_base_expansion (r + s + 1) β := h_min_element β h_sa_bound p_j_eq_two_false
      have h_beta_lt_bound : ∀ i, β i < r + s + 1 := by
        intro i
        have h1 : β i ≤ r := by
          rw [← h_sa_bound]
          exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h_beta_lt_bound_2 : ∀ i, β₀ i < r + s + 1 := by
        intro i
        have h1 : β₀ i ≤ r := by
          rw [← min_base_expansion]
          exact Finset.single_le_sum (f := β₀) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have kernel_nonzero : nat_base_expansion (r + s + 1) β₀ ≠ nat_base_expansion (r + s + 1) β := fun heq =>
        h_beta_2 (nat_base_expansion_injective (r + s + 1) (by omega) h β β₀ h_beta_lt_bound h_beta_lt_bound_2 heq.symm)
      have hstrict : nat_base_expansion (r + s + 1) β₀ < nat_base_expansion (r + s + 1) β :=
        lt_of_le_of_ne base_expansion_le kernel_nonzero
      have h_sum_diff_eq_s : ∑ i, (α i - β i) = s := by
        have h1 : ∑ i, ((α i - β i) + β i) = ∑ i, α i :=
          Finset.sum_congr rfl fun i _ => by
            have := mod_range_le_2 i
            omega
        rw [Finset.sum_add_distrib, h_sa_bound, sum_alpha_eq] at h1
        omega
      have hsplit : nat_base_expansion (r + s + 1) β + nat_base_expansion (r + s + 1) (fun i => α i - β i)
          = nat_base_expansion (r + s + 1) α := by
        rw [← nat_base_expansion_additive]
        exact congrArg (nat_base_expansion (r + s + 1)) (funext fun i => by
          show β i + (α i - β i) = α i
          have := mod_range_le_2 i
          omega)
      have h_expansion_lt : nat_base_expansion (r + s + 1) (fun i => α i - β i) < nat_base_expansion (r + s + 1) γ₀ := by
        omega
      have hgmem : iterated_derivation_apply_ideal_sheaf_smooth_resolution D (fun i => α i - β i) g ∈ IsLocalRing.maximalIdeal R := by
        by_contra absurd_contradiction
        exact absurd (h_min_expansion_2 _ h_sum_diff_eq_s absurd_contradiction) (by omega)
      exact Ideal.mul_mem_left _ _ hgmem

theorem valuation_mul_additive_ideal_sheaf_smooth_resolution {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_d_mul_d_inv : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (f g : R) :
    element_order (f * g) = element_order f + element_order g := by
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · subst rational_in_zmultiples_implies_zero
    rw [zero_mul, element_order_zero]
    exact le_antisymm le_self_add le_top
  · by_cases hg0 : g = 0
    · subst hg0
      rw [mul_zero, element_order_zero]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (nonzero_has_nontrivial_order rational_in_zmultiples_implies_zero)
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (nonzero_has_nontrivial_order hg0)
      have hfr : f ∈ IsLocalRing.maximalIdeal R ^ r := (element_order_le_iff_mem_pow f r).mp (le_of_eq hr)
      have bilinear_form_neg_left : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (element_order_le_iff_mem_pow f (r + 1)).mpr hc
        rw [← hr] at hle
        have logHeight_nat_bound : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have hgs : g ∈ IsLocalRing.maximalIdeal R ^ s := (element_order_le_iff_mem_pow g s).mp (le_of_eq hs)
      have hgn : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (element_order_le_iff_mem_pow g (s + 1)).mpr hc
        rw [← hs] at hle
        have logHeight_nat_bound : s + 1 ≤ s := by exact_mod_cast hle
        omega
      have h1 : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hfr hgs
      have h2 : f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        valuation_mul_not_too_high x D hx hD h_d_mul_d_inv hunit hfr bilinear_form_neg_left hgs hgn
      rw [order_eq_degree h1 h2, ← hr, ← hs]
      exact Nat.cast_add r s

theorem valuation_ideal_mul_additive {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_d_mul_d_inv : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I J : Ideal R) :
    ideal_order (I * J) = ideal_order I + ideal_order J := by
  by_cases hI : I = ⊥
  · subst hI
    have main_result_assembled_ultrametric_germ_davenport : (⊥ : Ideal R) * J = ⊥ := by
      refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
      intro a ha b _
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, zero_mul]
    rw [main_result_assembled_ultrametric_germ_davenport, ideal_order_bot_is_top]
    exact le_antisymm le_self_add le_top
  · by_cases left_kernel_of_one_minus_eps : J = ⊥
    · subst left_kernel_of_one_minus_eps
      have main_result_assembled_ultrametric_germ_davenport : I * (⊥ : Ideal R) = ⊥ := by
        refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
        intro a _ b hb
        rw [Ideal.mem_bot] at hb ⊢
        rw [hb, mul_zero]
      rw [main_result_assembled_ultrametric_germ_davenport, ideal_order_bot_is_top]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := ideal_order_finite_nat_noetherian hI
      obtain ⟨s, hs⟩ := ideal_order_finite_nat_noetherian left_kernel_of_one_minus_eps
      have h_intro_var_51 : I ≤ IsLocalRing.maximalIdeal R ^ r :=
        (ideal_order_le_iff_contained I r).mp (le_of_eq hr.symm)
      have hJs : J ≤ IsLocalRing.maximalIdeal R ^ s :=
        (ideal_order_le_iff_contained J s).mp (le_of_eq hs.symm)
      have hIn : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (ideal_order_le_iff_contained I (r + 1)).mpr hc
        rw [hr] at hle
        have logHeight_nat_bound : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have h_j_le_pow_n : ¬ J ≤ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (ideal_order_le_iff_contained J (s + 1)).mpr hc
        rw [hs] at hle
        have logHeight_nat_bound : s + 1 ≤ s := by exact_mod_cast hle
        omega
      obtain ⟨a, haI, han⟩ : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        by_contra hc
        push Not at hc
        exact hIn fun y hy => hc y hy
      obtain ⟨b, h_left_kernel_4, number_field_height_bound_main⟩ : ∃ b ∈ J, b ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        by_contra hc
        push Not at hc
        exact h_j_le_pow_n fun y hy => hc y hy
      have hmul : a * b ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        valuation_mul_not_too_high x D hx hD h_d_mul_d_inv hunit (h_intro_var_51 haI) han (hJs h_left_kernel_4) number_field_height_bound_main
      have h1 : ¬ I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s + 1) := fun hc =>
        hmul (hc (Ideal.mul_mem_mul haI h_left_kernel_4))
      have h2 : I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mono h_intro_var_51 hJs
      rw [ideal_order_eq_degree h2 h1, hr, hs]
      exact Nat.cast_add r s

theorem valuation_ideal_pow {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_d_mul_d_inv : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I : Ideal R) (c : ℕ) :
    ideal_order (I ^ c) = (c : ℕ∞) * ideal_order I := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, ideal_order_top_is_zero]
    simp
  | succ c ih =>
    rw [pow_succ, valuation_ideal_mul_additive x D hx hD h_d_mul_d_inv hunit, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

end ideal_sheaf_smooth_resolution
