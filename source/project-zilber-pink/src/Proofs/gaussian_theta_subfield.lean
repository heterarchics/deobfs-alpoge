module
public import Proofs.gaussian_theta_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

def diagonal_index_gaussian_theta_transformations (j : Fin g) : upper_triangle_indices g := ⟨(j, j), le_rfl⟩

def subadditivity_condition_gaussian_theta_transformations (m : upper_triangle_indices g → ℤ) : Prop :=
  ∀ p : upper_triangle_indices g, 2 * |m p| ≤ m (diagonal_index_gaussian_theta_transformations p.1.1) + m (diagonal_index_gaussian_theta_transformations p.1.2)

def diagonal_sum_gaussian_theta_transformations_3 (m : upper_triangle_indices g → ℤ) : ℤ := ∑ j, m (diagonal_index_gaussian_theta_transformations j)

def theta_exponential_factor (M d : ℕ) (m : upper_triangle_indices g → ℤ) (x : extended_domain_as_option g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def adjoined_subfield (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {root_of_unity_exponential M}).toSubfield

def admissible_series_representability (L : Subfield ℂ) (M : ℕ) (F : localized_ring_gaussian_theta_transformations g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → upper_triangle_indices g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, subadditivity_condition_gaussian_theta_transformations (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 (m i) ≤ B}.Finite) ∧
    ∀ x : invertible_matrix_opens g, HasSum (fun i => a i * theta_exponential_factor M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * theta_exponential_factor M (d i) (m i) x.1‖

theorem valid_index_nonneg_degree {m : upper_triangle_indices g → ℤ} (h : subadditivity_condition_gaussian_theta_transformations m) : 0 ≤ diagonal_sum_gaussian_theta_transformations_3 m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (diagonal_index_gaussian_theta_transformations j)| ≤ m (diagonal_index_gaussian_theta_transformations j) + m (diagonal_index_gaussian_theta_transformations j) := h (diagonal_index_gaussian_theta_transformations j)
  have h2 := abs_nonneg (m (diagonal_index_gaussian_theta_transformations j))
  linarith

theorem subadditivity_condition_gaussian_theta_transformations.add {m m' : upper_triangle_indices g → ℤ} (h : subadditivity_condition_gaussian_theta_transformations m)
    (h' : subadditivity_condition_gaussian_theta_transformations m') : subadditivity_condition_gaussian_theta_transformations (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem admissible_series_representability.mono {L L' : Subfield ℂ} {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (h : L ≤ L') (hF : admissible_series_representability L M F) :
    admissible_series_representability L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem zero_index_valid : subadditivity_condition_gaussian_theta_transformations (0 : upper_triangle_indices g → ℤ) := by
  intro p
  simp

private theorem basis_fn_zero_index (M d : ℕ) (x : extended_domain_as_option g → ℂ) :
    theta_exponential_factor M d (0 : upper_triangle_indices g → ℤ) x = x none ^ d := by
  simp [theta_exponential_factor]

theorem admissible_algebra_map {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    admissible_series_representability L M (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => zero_index_valid,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have boolean_component_weight : (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) a).1 x = a := rfl
  rw [boolean_component_weight]
  convert hasSum_fintype (fun _ : Unit => a * theta_exponential_factor M 0 (0 : upper_triangle_indices g → ℤ) x.1) using 1
  simp [basis_fn_zero_index]

theorem admissible_zero_function (L : Subfield ℂ) (M : ℕ) : admissible_series_representability L M (scalar_at_none g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => zero_index_valid,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have boolean_component_weight : (scalar_at_none g).1 x = x.1 none := rfl
  rw [boolean_component_weight]
  convert hasSum_fintype (fun _ : Unit => 1 * theta_exponential_factor M 1 (0 : upper_triangle_indices g → ℤ) x.1) using 1
  simp [basis_fn_zero_index]

theorem admissible_series_representability.add {L : Subfield ℂ} {M : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability L M F)
    (hG : admissible_series_representability L M G) : admissible_series_representability L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', h_frobenius, hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((h_frobenius D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have boolean_component_weight : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [boolean_component_weight]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem admissible_series_representability.smul {L : Subfield ℂ} {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability L M F) {a : ℂ}
    (ha : a ∈ L) : admissible_series_representability L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have boolean_component_weight : (a • F).1 x = a * F.1 x := rfl
  rw [boolean_component_weight]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem basis_fn_periodic_shift {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : upper_triangle_indices g → ℤ)
    (x : extended_domain_as_option g → ℂ) (p : upper_triangle_indices g) :
    theta_exponential_factor M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = theta_exponential_factor M d m x := by
  set y : extended_domain_as_option g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have log_height_bound_2 : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : extended_domain_as_option g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => log_height_bound_2 q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have exp_nilpotent_intertiner : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold theta_exponential_factor
  rw [hnone, hsum, mul_add, exp_add, exp_nilpotent_intertiner, mul_one]

theorem admissible_series_representability.admissible_fn_periodic {L : Subfield ℂ} {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability L M F)
    (x : invertible_matrix_opens g) (p : upper_triangle_indices g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ invertible_matrix_opens g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : invertible_matrix_opens g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [basis_fn_periodic_shift hM] at h1
  exact h1.unique h2

end bounded_height_framework.gaussian_theta_transformations
