import Mathlib
import Background.differential_ideal_closure
import Background.ideal_order_maximal_power

namespace ideal_sheaf_smooth_resolution

open IsLocalRing

noncomputable def weighted_derivation_sum_ideal_sheaf_smooth_resolution (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) : Derivation k R R :=
  ∑ i, x i • D i

private theorem sum_smul_deriv_apply (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} (s : Finset ι) (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    (∑ i ∈ s, x i • D i) a = ∑ i ∈ s, x i * D i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul, ih]

theorem weighted_derivation_sum_apply (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D a = ∑ i, x i * D i a := by
  show (∑ i, x i • D i) a = ∑ i, x i * D i a
  exact sum_smul_deriv_apply k Finset.univ x D a

theorem weighted_derivation_sum_in_span (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D a ∈ Ideal.span (Set.range x) := by
  rw [weighted_derivation_sum_apply]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem weighted_derivation_dual_basis_identity (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (j : ι) :
    weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (x j) = x j := by
  rw [weighted_derivation_sum_apply]
  simp [hD]

private theorem weighted_derivation_minus_id_in_span_squared (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {f : R}
    (hf : f ∈ Ideal.span (Set.range x)) :
    weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D f - f ∈ Ideal.span (Set.range x) ^ 2 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      rw [weighted_derivation_dual_basis_identity k x D hD j, sub_self]
      exact Submodule.zero_mem _
  | zero =>
      rw [map_zero, sub_zero]
      exact Submodule.zero_mem _
  | add a b _ _ iha ihb =>
      have key : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (a + b) - (a + b)
          = (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D a - a) + (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D b - b) := by
        rw [map_add]; ring
      rw [key]
      exact Submodule.add_mem _ iha ihb
  | smul c a ha iha =>
      have key : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (c • a) - c • a
          = c * (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D a - a) + a * weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D c := by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [key]
      refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ iha) ?_
      have h2 := Ideal.mul_mem_mul ha (weighted_derivation_sum_in_span k x D c)
      rwa [← pow_two] at h2

private theorem weighted_derivation_power_r_congruence (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) :
    ∀ f : R, f ∈ Ideal.span (Set.range x) ^ r →
      weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  induction r with
  | zero =>
      intro f _
      have h := weighted_derivation_sum_in_span k x D f
      simpa using h
  | succ r ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        have h_sum_elim_comp := weighted_derivation_minus_id_in_span_squared k x D hD hb
        have alpha_is_integral := ih a ha
        have h1 : a * (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D b - b) ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have h := Ideal.mul_mem_mul ha h_sum_elim_comp
          rwa [← pow_add] at h
        have h2 : (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D a - (r : R) * a) * b
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have hb1 : b ∈ Ideal.span (Set.range x) ^ 1 := by rwa [pow_one]
          have h := Ideal.mul_mem_mul alpha_is_integral hb1
          have e : r + 1 + 1 = r + 2 := by omega
          rw [← pow_add, e] at h
          exact h
        have key : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            = a * (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D b - b) + (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D a - (r : R) * a) * b := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        have hres : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          rw [key]
          exact Submodule.add_mem _ h1 h2
        exact hres
      · intro y z hy hz
        have key : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            = (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D y - ((r + 1 : ℕ) : R) * y)
              + (weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D z - ((r + 1 : ℕ) : R) * z) := by
          rw [map_add]; ring
        have hres : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            ∈ Ideal.span (Set.range x) ^ (r + 1 + 1) := by
          rw [key]
          exact Submodule.add_mem _ hy hz
        exact hres

theorem weighted_derivation_power_r_congruence_public (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) {f : R}
    (hf : f ∈ Ideal.span (Set.range x) ^ r) :
    weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) :=
  weighted_derivation_power_r_congruence k x D hD r f hf

theorem weighted_derivation_power_r_membership (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {f : R} (hf : f ∈ Ideal.span (Set.range x) ^ r)
    (bilinear_form_action_on_basis : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ r) :
    f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  have hgen : ∀ i, x i * D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    intro i
    have hx1 : x i ∈ Ideal.span (Set.range x) ^ 1 := by
      rw [pow_one]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h := Ideal.mul_mem_mul hx1 (bilinear_form_action_on_basis i)
    rw [← pow_add, Nat.add_comm 1 r] at h
    exact h
  have h1 : weighted_derivation_sum_ideal_sheaf_smooth_resolution k x D f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    rw [weighted_derivation_sum_apply]
    exact Ideal.sum_mem _ fun i _ => hgen i
  have h2 := weighted_derivation_power_r_congruence_public k x D hD r hf
  have h3 : (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    have h := Submodule.sub_mem _ h1 h2
    simpa using h
  obtain ⟨u, hu⟩ := hr
  have key : (↑u⁻¹ : R) * ((r : R) * f) = f := by
    rw [← hu, ← mul_assoc, u.inv_mul, one_mul]
  rw [← key]
  exact Ideal.mul_mem_left _ _ h3

theorem jacobi_order_bound (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {I : Ideal R} (h1 : I ≤ Ideal.span (Set.range x) ^ r)
    (h2 : ¬ I ≤ Ideal.span (Set.range x) ^ (r + 1)) :
    ¬ derivation_closure_ideal k I ≤ Ideal.span (Set.range x) ^ r := by
  intro h
  apply h2
  intro f hf
  exact weighted_derivation_power_r_membership k x D hD hr (h1 hf)
    (fun i => h (derivation_maps_into_differential_ideal k I (D i) hf))

theorem nat_cast_is_unit_in_rat_algebra (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : R) := by
  have quadratic_form_real_part_nonnegativity : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((n : ℕ) : R) = algebraMap ℚ R ((n : ℕ) : ℚ) := (map_natCast (algebraMap ℚ R) n).symm
  refine ⟨⟨((n : ℕ) : R), algebraMap ℚ R ((n : ℚ)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [h, ← map_mul, mul_inv_cancel₀ quadratic_form_real_part_nonnegativity, map_one]
  · rw [h, ← map_mul, inv_mul_cancel₀ quadratic_form_real_part_nonnegativity, map_one]

private theorem enat_eq_of_succ_not_le (n : ℕ) (a : ℕ∞) (h1 : (n : ℕ∞) ≤ a)
    (h2 : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ a) : a = (n : ℕ∞) := by
  rcases eq_top_or_lt_top a with rfl | hlt
  · exact absurd le_top h2
  · lift a to ℕ using hlt.ne
    have hn : n ≤ a := by exact_mod_cast h1
    have hn2 : ¬ (n + 1 ≤ a) := by
      intro hc
      exact h2 (by exact_mod_cast hc)
    have ha : a = n := by omega
    exact_mod_cast ha

theorem jacobian_ideal_order_decreases_by_one (k : Type*) [CommRing k] {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : ideal_order I = (r : ℕ∞)) :
    ideal_order (derivation_closure_ideal k I) = ((r - 1 : ℕ) : ℕ∞) := by
  have h_intro_var_57 : I ≤ IsLocalRing.maximalIdeal R ^ r := (ideal_order_le_iff_contained I r).mp hI.ge
  have h_not_le_max_ideal : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
    intro hc
    have h := (ideal_order_le_iff_contained I (r + 1)).mpr hc
    rw [hI] at h
    have h' : r + 1 ≤ r := by exact_mod_cast h
    omega
  have h_is_unit_9 : IsUnit ((r : ℕ) : R) := hunit r hr
  have hnot : ¬ derivation_closure_ideal k I ≤ Ideal.span (Set.range x) ^ r :=
    jacobi_order_bound k x D hD h_is_unit_9 (by rw [hx]; exact h_intro_var_57) (by rw [hx]; exact h_not_le_max_ideal)
  have hle : derivation_closure_ideal k I ≤ IsLocalRing.maximalIdeal R ^ (r - 1) :=
    jacobic_submodule_of_le_power k h_intro_var_57
  have h1 : ((r - 1 : ℕ) : ℕ∞) ≤ ideal_order (derivation_closure_ideal k I) :=
    (ideal_order_le_iff_contained _ (r - 1)).mpr hle
  have h2 : ¬ (((r - 1) + 1 : ℕ) : ℕ∞) ≤ ideal_order (derivation_closure_ideal k I) := by
    intro hc
    have h := (ideal_order_le_iff_contained _ ((r - 1) + 1)).mp hc
    apply hnot
    rw [hx]
    have h_r_le_r_prime : (r - 1) + 1 = r := by omega
    rwa [h_r_le_r_prime] at h
  exact enat_eq_of_succ_not_le (r - 1) _ h1 h2

theorem iterated_jacobian_ideal_order (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hI : ideal_order I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    ideal_order (jacobic_iterate k j I) = ((r - j : ℕ) : ℕ∞) := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [jacobic_iterate_zero, Nat.sub_zero]
      exact hI
  | succ j ih =>
      intro hj
      have hj' : j ≤ r := by omega
      have decay_bounds := ih hj'
      have h1 : 1 ≤ r - j := by omega
      have h := jacobian_ideal_order_decreases_by_one k x D hD hx hunit h1 decay_bounds
      rw [jacobic_iterate_succ]
      have heq : r - j - 1 = r - (j + 1) := by omega
      rwa [heq] at h

theorem jacobian_ideal_order_decreases_by_one_rat (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : ideal_order I = (r : ℕ∞)) :
    ideal_order (derivation_closure_ideal k I) = ((r - 1 : ℕ) : ℕ∞) :=
  jacobian_ideal_order_decreases_by_one k x D hD hx (fun _ hn => nat_cast_is_unit_in_rat_algebra R hn) hr hI

theorem iterated_jacobian_ideal_order_rat (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hI : ideal_order I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    ideal_order (jacobic_iterate k j I) = ((r - j : ℕ) : ℕ∞) :=
  iterated_jacobian_ideal_order k x D hD hx (fun _ hn => nat_cast_is_unit_in_rat_algebra R hn) hI hj

end ideal_sheaf_smooth_resolution
