import Proofs.field_embedding_finiteness
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
open NumberField Finset
open Module (finrank)
open E (vector_field_and_frame_conditions)
open lie_adjugation_intertwining.contraction_like_map (ring_hom_extension_exists)
variable {K : Type} [Field K]
variable {l : ℕ} [hl : Fact l.Prime]
theorem sc_class_implies_growth_property [fast_growing_bounds_algebraic.T.Sc] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.galois_finite_fiber_bound := by
  classical
  refine ⟨Fintype.card (ZMod 8 × Prop × Prop → Prop), fun f => ?_⟩
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := prime_count_in_range (2 ^ f)
  obtain ⟨r, r1, r2⟩ : ∃ r : P → ℂ, (∀ p, r p * r p = (p : ℕ)) ∧ ∀ p, starRingEnd ℂ (r p) = r p :=
    ⟨fun p => (√(p : ℕ) : ℝ), fun p => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast], fun _ => Complex.conj_ofReal _⟩
  have fd := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range r) (Set.forall_mem_range.2 fun p =>
    IsIntegral.of_pow two_pos (by rw [sq, r1]; exact isIntegral_natCast _))
  have : NumberField (IntermediateField.adjoin ℚ (Set.range r)) := { to_finiteDimensional := fd }
  have m : ∀ p, r p ∈ IntermediateField.adjoin ℚ (Set.range r) := fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have ind : ∀ E : Subfield ℂ, (∀ p, r p ∈ E) → ∀ z ∈ IntermediateField.adjoin ℚ (Set.range r), z ∈ E := fun E h z c =>
    IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by
      rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ _).2 (Set.range_subset_iff.2 h) c
  have s := fun (σ : ℂ ≃+* ℂ) p => reindexed_product_function σ.toRingHom (r1 p) (r1 p)
  refine ⟨_, _, combined_gauge_map (a := 2 ^ f) (S := Set.range r) (by
    rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans_eq (by simp [p2])) (Set.forall_mem_range.2 fun p : P =>
      sqrt_integral_bounded (p := (p.1 : ℕ)) (H := 2 ^ 2 ^ f) (by simpa using r1 p) (by exact_mod_cast two_pow_le_ack_three p p.2)), fd, (Nat.pow_le_pow_iff_right one_lt_two).1 (p2.symm.trans_le (few_optimal_unfold (fun _ c => p1 c) (fun p => ⟨_, m p⟩)
    fun p => Subtype.ext (r1 p))), fun z c σ => ⟨ind ((IntermediateField.adjoin ℚ (Set.range r)).toSubfield.comap σ.toRingHom)
      (fun p => Subfield.mem_comap.2 ((s σ p).elim (fun e => e.symm ▸ m p) fun e => e.symm ▸ neg_mem (m p))) z c,
    ind ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) r2 z c⟩, fun l _ v => ?_⟩
  let cl : P → ZMod 8 × Prop × Prop := fun p => ((p : ℕ), (p : ℕ) = l, quadraticChar (ZMod l) (p : ℕ) = 1)
  have k : ∀ σ, v.direct_sum_decomposition σ → ∀ p, σ (r p) = r p ↔ ∃ q, cl q = cl p ∧ σ (r q) = r q := fun σ h p =>
    ⟨fun c => ⟨p, rfl, c⟩, fun ⟨q, c, d⟩ => by
      obtain ⟨y, w⟩ := Z_satisfies_relation (l := l) (p1 q.2) (p1 p.2) (congrArg (·.1) c) (iff_of_eq (congrArg (·.2.1) c))
        (iff_of_eq (congrArg (·.2.2) c))
      have := commuting_ad_eigenvalue_action v h (r := r q * r p) (by rw [mul_mul_mul_comm, r1, r1, Nat.cast_mul]) w
      rw [map_mul, d] at this
      exact mul_left_cancel₀ (left_ne_zero_of_mul ((r1 q).trans_ne (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero (p1 q.2))))) this⟩
  refine (finite_selection_bound (fun (σ : ℂ ≃+* ℂ) c => ∃ q, cl q = c ∧ σ (r q) = r q) v.direct_sum_decomposition).imp fun _ e => ⟨e.1, fun σ h => (e.2 σ h).imp
    fun τ c => ⟨c.1, ind (σ.toRingHom.eqLocusField τ.toRingHom) fun p => ?_⟩⟩
  have := (k τ c.2.1 p).trans ((iff_of_eq (congrFun c.2.2 (cl p))).trans (k σ h p).symm)
  by_cases d : σ (r p) = r p
  · exact d.trans (this.2 d).symm
  · exact ((s σ p).resolve_left d).trans ((s τ p).resolve_left (mt this.1 d)).symm
end almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
