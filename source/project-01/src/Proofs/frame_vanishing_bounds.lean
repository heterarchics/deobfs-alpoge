module
public import Proofs.mellin_transform_bounds
public import Proofs.localized_ring_degree_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex

variable {g M : ℕ}

def bounded_coefficient_representation_frame_existence_vanishing_bounds (M d H E : ℕ) (F : localized_ring_gaussian_theta_transformations g) : Prop :=
  admissible_series_representability ⊤ M F ∧ is_polynomial_of_degree d F ∧ ∀ m : upper_triangle_indices g → ℤ, ∃ w : Fin (8 * M ^ 2) → ℤ,
    fourier_transform_linear_map M d m F = ∑ j, (w j : ℂ) * root_of_unity_exponential M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ H * ((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1) ^ E

private theorem base_root_of_unity (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem exists_sparse_approximation (hM : 0 < M) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (n : ι → ℕ) :
    ∃ w : Fin (8 * M ^ 2) → ℤ, ∑ i ∈ s, (c i : ℂ) * root_of_unity_exponential M ^ n i = ∑ j, (w j : ℂ) * root_of_unity_exponential M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ ∑ i ∈ s, |c i| := by
  classical
  have hN : 0 < 8 * M ^ 2 := by positivity
  let f : ι → Fin (8 * M ^ 2) := fun i => ⟨n i % (8 * M ^ 2), Nat.mod_lt _ hN⟩
  have house_pow_le_pow_house : ∀ i, root_of_unity_exponential M ^ n i = root_of_unity_exponential M ^ (f i : ℕ) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod (n i) (8 * M ^ 2)]
    rw [pow_add, pow_mul, base_root_of_unity hM, one_pow, one_mul]
  refine ⟨fun j => ∑ i ∈ s with f i = j, c i, ?_, ?_⟩
  · calc ∑ i ∈ s, (c i : ℂ) * root_of_unity_exponential M ^ n i = ∑ i ∈ s, (c i : ℂ) * root_of_unity_exponential M ^ (f i : ℕ) :=
          Finset.sum_congr rfl fun i _ => by rw [house_pow_le_pow_house]
      _ = ∑ j, ∑ i ∈ s with f i = j, (c i : ℂ) * root_of_unity_exponential M ^ (f i : ℕ) := (Finset.sum_fiberwise s f _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
  · calc ∑ j, |∑ i ∈ s with f i = j, c i| ≤ ∑ j, ∑ i ∈ s with f i = j, |c i| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |c i| := Finset.sum_fiberwise s f _

private theorem evaluation_additive_frame_existence_vanishing_bounds (m m₁ : upper_triangle_indices g → ℤ) :
    diagonal_sum_gaussian_theta_transformations_3 (m - m₁) = diagonal_sum_gaussian_theta_transformations_3 m - diagonal_sum_gaussian_theta_transformations_3 m₁ := by
  simp only [diagonal_sum_gaussian_theta_transformations_3, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem monomial_evaluation_is_indicator (hM : 0 < M) (d₀ : ℕ) {F : localized_ring_gaussian_theta_transformations g}
    (hF : ∀ x : invertible_matrix_opens g, F.1 x = x.1 none ^ d₀) (m : upper_triangle_indices g → ℤ) :
    fourier_transform_linear_map M d₀ m F = if m = 0 then 1 else 0 := by
  have hadm : subadditivity_condition_gaussian_theta_transformations (0 : upper_triangle_indices g → ℤ) := fun p => by simp
  rw [fourier_coefficient_extraction hM (I := Unit) (d := fun _ => d₀) (m := fun _ => 0) (a := fun _ => 1)
    (fun _ => hadm) (fun _ _ => Set.toFinite _) (fun x => ⟨?_, (hasSum_fintype _).summable⟩) d₀ m]
  · simp [eq_comm]
  · rw [hF x]
    convert hasSum_fintype (fun _ : Unit => (1 : ℂ) * theta_exponential_factor M d₀ (0 : upper_triangle_indices g → ℤ) x.1) using 1
    simp [theta_exponential_factor]

theorem bounded_coefficients_pointwise {m : upper_triangle_indices g → ℤ} (hm : subadditivity_condition_gaussian_theta_transformations m) {T : ℤ}
    (hT : diagonal_sum_gaussian_theta_transformations_3 m ≤ T) (p : upper_triangle_indices g) : |m p| ≤ T := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index_gaussian_theta_transformations j) := fun j => by
    have h1 : 2 * |m (diagonal_index_gaussian_theta_transformations j)| ≤ m (diagonal_index_gaussian_theta_transformations j) + m (diagonal_index_gaussian_theta_transformations j) := hm (diagonal_index_gaussian_theta_transformations j)
    have h2 := abs_nonneg (m (diagonal_index_gaussian_theta_transformations j))
    linarith
  have hle : ∀ j, m (diagonal_index_gaussian_theta_transformations j) ≤ T := fun j =>
    (Finset.single_le_sum (fun i _ => hdiag i) (Finset.mem_univ j)).trans hT
  have h1 := hm p
  have h2 := hle p.1.1
  have h3 := hle p.1.2
  linarith

theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.mono {d H H' E E' : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F) (hH : H ≤ H') (hE : E ≤ E') :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M d H' E' F := by
  refine ⟨hF.1, hF.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨w, hw, hb.trans ?_⟩
  have h1 : (1 : ℤ) ≤ ((diagonal_sum_gaussian_theta_transformations_3 m).toNat : ℤ) + 1 := by omega
  exact mul_le_mul (by exact_mod_cast hH) (pow_le_pow_right₀ h1 hE) (by positivity) (by positivity)

private theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.computable_rep_preserved_under_eq {d d' H H' E E' : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F) (hd : d = d')
    (hH : H = H') (hE : E = E') : bounded_coefficient_representation_frame_existence_vanishing_bounds M d' H' E' F := by
  subst hd hH hE
  exact hF

private theorem bound_predicate_zero {d H E : ℕ} : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E (0 : localized_ring_gaussian_theta_transformations g) := by
  refine ⟨?_, zero_element_has_degree_zero_in_localized_ring d, fun m => ⟨0, by simp, by simp⟩⟩
  simpa using admissible_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem ⊤)

theorem bound_predicate_one (hM : 0 < M) : bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 1 0 (1 : localized_ring_gaussian_theta_transformations g) := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa using admissible_algebra_map (g := g) (L := ⊤) M (Subfield.one_mem ⊤)
  · simpa using degree_algebraMap_eq_zero (g := g) 1
  · obtain ⟨w, hw, hb⟩ := exists_sparse_approximation hM (Finset.univ : Finset Unit)
      (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
    refine ⟨w, ?_, hb.trans ?_⟩
    · rw [← hw, monomial_evaluation_is_indicator hM 0 (fun x => by rw [pow_zero]; rfl) m]
      split_ifs <;> simp
    · split_ifs <;> simp

theorem bound_predicate_generator (hM : 0 < M) : bounded_coefficient_representation_frame_existence_vanishing_bounds M 1 1 0 (scalar_at_none g) := by
  refine ⟨admissible_zero_function ⊤ M, degree_one_eq_one, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := exists_sparse_approximation hM (Finset.univ : Finset Unit)
    (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [← hw, monomial_evaluation_is_indicator hM 1 (fun x => by rw [pow_one]; rfl) m]
    split_ifs <;> simp
  · split_ifs <;> simp

theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.add {d H H' E : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F) (hG : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H' E G) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M d (H + H') E (F + G) := by
  refine ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := hG.2.2 m
  refine ⟨w + w', ?_, ?_⟩
  · rw [map_add, hw, hw', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · calc ∑ j, |(w + w') j| ≤ ∑ j, |w j| + ∑ j, |w' j| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ _ := by
          push_cast
          linarith

theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.bound_predicate_smul {d H E : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F) (a : ℤ) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M d (a.natAbs * H) E ((a : ℂ) • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨fun j => a * w j, ?_, ?_⟩
  · rw [map_smul, hw, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)

theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.bound_predicate_pow_M (hM : 0 < M) {d H E : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F)
    (e : ℕ) : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E (root_of_unity_exponential M ^ e • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := exists_sparse_approximation hM Finset.univ w (fun j => (j : ℕ) + e)
  refine ⟨w', ?_, hb'.trans hb⟩
  rw [map_smul, hw, smul_eq_mul, Finset.mul_sum, ← hw']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem bound_predicate_finset_sum {ι : Type*} (s : Finset ι) {d E : ℕ} (H : ι → ℕ) (F : ι → localized_ring_gaussian_theta_transformations g)
    (hF : ∀ i ∈ s, bounded_coefficient_representation_frame_existence_vanishing_bounds M d (H i) E (F i)) : bounded_coefficient_representation_frame_existence_vanishing_bounds M d (∑ i ∈ s, H i) E (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bound_predicate_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.mul (hM : 0 < M) {d d' H H' E E' : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F)
    (hG : bounded_coefficient_representation_frame_existence_vanishing_bounds M d' H' E' G) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M (d + d') (2 ^ Fintype.card (upper_triangle_indices g) * H * H') (E + E' + Fintype.card (upper_triangle_indices g))
      (F * G) := by
  classical
  refine ⟨hF.1.mul hG.1, hF.2.1.mul hG.2.1, fun m => ?_⟩
  choose w₁ hw₁ hb₁ using hF.2.2
  choose w₂ hw₂ hb₂ using hG.2.2
  set t := (diagonal_sum_gaussian_theta_transformations_3 m).toNat with ht
  have htm : diagonal_sum_gaussian_theta_transformations_3 m ≤ t := Int.self_le_toNat _
  set s := (Fintype.piFinset fun _ : upper_triangle_indices g => Finset.Icc (-(t : ℤ)) t).filter
    (fun m₁ => subadditivity_condition_gaussian_theta_transformations m₁ ∧ subadditivity_condition_gaussian_theta_transformations (m - m₁)) with hs
  have pred_trace : ∀ m₁, subadditivity_condition_gaussian_theta_transformations m₁ → subadditivity_condition_gaussian_theta_transformations (m - m₁) →
      diagonal_sum_gaussian_theta_transformations_3 m₁ ≤ t ∧ diagonal_sum_gaussian_theta_transformations_3 (m - m₁) ≤ t := by
    intro m₁ h1 h2
    have e1 := valid_index_nonneg_degree h1
    have e2 := valid_index_nonneg_degree h2
    have phi_preserves_sum_condition := evaluation_additive_frame_existence_vanishing_bounds m m₁
    constructor <;> linarith
  have hsub : ∀ m₁, subadditivity_condition_gaussian_theta_transformations m₁ → subadditivity_condition_gaussian_theta_transformations (m - m₁) → m₁ ∈ s := by
    intro m₁ h1 h2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p => Finset.mem_Icc.mpr
      (abs_le.mp (bounded_coefficients_pointwise h1 (pred_trace m₁ h1 h2).1 p)), h1, h2⟩
  obtain ⟨w, hw, hb⟩ := exists_sparse_approximation hM (s ×ˢ (Finset.univ ×ˢ Finset.univ))
    (fun x => w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2) (fun x => (x.2.1 : ℕ) + (x.2.2 : ℕ))
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [mellin_transform_product_formula hM hF.1 hG.1 hF.2.1 hG.2.1 m s hsub, ← hw, Finset.sum_product]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_product, hw₁, hw₂, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    push_cast
    ring
  · have hcard : (s.card : ℤ) ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (upper_triangle_indices g) := by
      have h := Finset.card_filter_le (Fintype.piFinset fun _ : upper_triangle_indices g => Finset.Icc (-(t : ℤ)) t)
        (fun m₁ => subadditivity_condition_gaussian_theta_transformations m₁ ∧ subadditivity_condition_gaussian_theta_transformations (m - m₁))
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at h
      have h2 : ((t : ℤ) + 1 - -(t : ℤ)).toNat = 2 * t + 1 := by omega
      rw [h2] at h
      exact_mod_cast h
    calc ∑ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), |w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2|
        = ∑ m₁ ∈ s, (∑ j, |w₁ m₁ j|) * ∑ k, |w₂ (m - m₁) k| := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_product, Finset.sum_mul_sum]
          simp only [abs_mul]
      _ ≤ ∑ m₁ ∈ s, ((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E') := by
          refine Finset.sum_le_sum fun m₁ hm₁ => ?_
          obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨nat_index_eq, pair_two_eq_add⟩ := pred_trace m₁ h1 h2
          have e1 : (((diagonal_sum_gaussian_theta_transformations_3 m₁).toNat : ℤ) + 1) ^ E ≤ ((t : ℤ) + 1) ^ E :=
            pow_le_pow_left₀ (by positivity) (by omega) E
          have e2 : (((diagonal_sum_gaussian_theta_transformations_3 (m - m₁)).toNat : ℤ) + 1) ^ E' ≤ ((t : ℤ) + 1) ^ E' :=
            pow_le_pow_left₀ (by positivity) (by omega) E'
          refine mul_le_mul ((hb₁ m₁).trans ?_) ((hb₂ _).trans ?_) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by positivity)
          · exact mul_le_mul_of_nonneg_left e1 (by positivity)
          · exact mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (s.card : ℤ) * (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (upper_triangle_indices g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
      _ ≤ (2 * ((t : ℤ) + 1)) ^ Fintype.card (upper_triangle_indices g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
          omega
      _ = _ := by
          rw [mul_pow]
          push_cast
          ring

theorem bound_predicate_finset_prod (hM : 0 < M) {ι : Type*} (s : Finset ι) (d H E : ι → ℕ) (F : ι → localized_ring_gaussian_theta_transformations g)
    (hF : ∀ i ∈ s, bounded_coefficient_representation_frame_existence_vanishing_bounds M (d i) (H i) (E i) (F i)) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M (∑ i ∈ s, d i) (∏ i ∈ s, 2 ^ Fintype.card (upper_triangle_indices g) * H i)
      (∑ i ∈ s, (E i + Fintype.card (upper_triangle_indices g))) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact bound_predicate_one hM
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((hF a (Finset.mem_insert_self a s)).mul hM (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).mono
      le_rfl (by omega)

theorem bounded_coefficient_representation_frame_existence_vanishing_bounds.pow (hM : 0 < M) {d H E : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : bounded_coefficient_representation_frame_existence_vanishing_bounds M d H E F) (k : ℕ) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M (d * k) ((2 ^ Fintype.card (upper_triangle_indices g) * H) ^ k) ((E + Fintype.card (upper_triangle_indices g)) * k)
      (F ^ k) := by
  induction k with
  | zero => simpa using bound_predicate_one (g := g) hM
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hM hF).computable_rep_preserved_under_eq (by ring) (by ring) (by ring)

end bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure
