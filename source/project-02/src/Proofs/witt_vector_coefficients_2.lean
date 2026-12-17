module
public import Proofs.p_adic_height_bound
public import Proofs.polynomial_filtration_bounds

@[expose] public section

noncomputable section

open entropy_decomposition_determinant

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev witt_vector_ring_hom (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

abbrev witt_vector_product_type (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := witt_vector_ring_hom p A → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def witt_vector_ring_hom.reduce_element (x : witt_vector_ring_hom p A) : A →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := WittVector.constantCoeff.comp x

variable (p) in
def lift_to_power_ring : A →+* witt_vector_product_type p A := RingHom.pi fun x => x.reduce_element

variable (p) in
def witt_v_coeff_one_map (a : A) : witt_vector_product_type p A := fun x => (x a).coeff 1

@[simp] theorem witt_coeff_zero_simp_lemma (a : A) (x : witt_vector_ring_hom p A) : lift_to_power_ring p a x = (x a).coeff 0 := rfl

variable (p) in
def witt_filter_submodule (Z : Set A) (n : ℕ) : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_product_type p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (lift_to_power_ring p)).prod * (t.map (witt_v_coeff_one_map p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem monotone_in_subset_and_degree (morphism_evaluation_at_points : Z ⊆ Z') (h : m ≤ n) : witt_filter_submodule p Z m ≤ witt_filter_submodule p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => morphism_evaluation_at_points (hs z hz), fun z hz => morphism_evaluation_at_points (ht z hz), hc.trans h, rfl⟩

theorem one_mem_zero_filtration : (1 : witt_vector_product_type p A) ∈ witt_filter_submodule p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem mul_mem_filtration {r s : witt_vector_product_type p A} (hr : r ∈ witt_filter_submodule p Z m) (hs : s ∈ witt_filter_submodule p Z n) :
    r * s ∈ witt_filter_submodule p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold witt_filter_submodule at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s₁, t₁, hs₁, ht₁, hc₁, rfl⟩, _, ⟨s₂, t₂, hs₂, ht₂, hc₂, rfl⟩, rfl⟩
  refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [hs₁ z hz, hs₂ z hz]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [ht₁ z hz, ht₂ z hz]
  · rw [Multiset.card_add, Multiset.card_add, mul_add]
    omega
  · simp only [Multiset.map_add, Multiset.prod_add]
    ring

theorem pow_mem_filtration {r : witt_vector_product_type p A} (hr : r ∈ witt_filter_submodule p Z m) (n : ℕ) : r ^ n ∈ witt_filter_submodule p Z (n * m) := by
  induction n with
  | zero => simpa using one_mem_zero_filtration
  | succ n ih => simpa [pow_succ, add_mul] using mul_mem_filtration ih hr

theorem finset_prod_mem_filtration {ι : Type} (s : Finset ι) {r : ι → witt_vector_product_type p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ witt_filter_submodule p Z (m i)) : ∏ i ∈ s, r i ∈ witt_filter_submodule p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_zero_filtration
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_filtration (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem generator_mem_filtration_one {z : A} (hz : z ∈ Z) : lift_to_power_ring p z ∈ witt_filter_submodule p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem frobenius_image_mem_filtration_p {z : A} (hz : z ∈ Z) : witt_v_coeff_one_map p z ∈ witt_filter_submodule p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def def_filtered_ring_structure : filtered_ring_structure_linear_recurrence_and_polynomial_bounds (witt_vector_product_type p A) where
  F a b := if a < 0 then ⊥ else (witt_filter_submodule p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (monotone_in_subset_and_degree subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (one_mem_zero_filtration : (1 : witt_vector_product_type p A) ∈ witt_filter_submodule p Z 0)
  mul_mem := by
    intro a a' b b' s t hs ht
    by_cases ha : a < 0
    · simp [ha] at hs
      simp [hs]
    by_cases ha' : a' < 0
    · simp [ha'] at ht
      simp [ht]
    have h : ¬ a + a' < 0 := by omega
    simp only [ha, ha', h, ↓reduceIte, Submodule.mem_toAddSubgroup] at hs ht ⊢
    refine monotone_in_subset_and_degree subset_rfl ?_ (mul_mem_filtration hs ht)
    rw [mul_add]
    omega

theorem filtered_ring_F_iff {a b : ℕ} {r : witt_vector_product_type p A} : r ∈ (def_filtered_ring_structure p Z).F a b ↔ r ∈ witt_filter_submodule p Z (a + p * b) := by
  simp only [def_filtered_ring_structure, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def def_approximation_property_linear_recurrence_and_polynomial_bounds {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : witt_vector_ring_hom p A, ∃ Φ : witt_vector_product_type p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ witt_filter_submodule p (Z f) (k * p), Φ = lift_to_power_ring p (β f) ^ p * r

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
