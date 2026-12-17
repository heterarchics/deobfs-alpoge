module
public import Proofs.field_approximation_condition
public import Proofs.field_sieve_galois_approximation
public import Proofs.lifting_data_existence
public import Proofs.field_encoding_injectivity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem ring_of_integers_embedding_exists (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def ring_of_integers_embedding (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (ring_of_integers_embedding_exists L)

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def root_threshold (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def scaled_count (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def bounded_finset_field_sieve_construction (Y N' : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := additive_combinatorics_sieve.three_element_test_set Y (w.scaled_count Y N')

structure bounded_ideal_data (ω : prime_weight_structure) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  m0_pos : 0 < m₀
  bound_by_k : (m₀ : ℝ) ≤ w.supported_by_K_only
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.root_threshold Y ≤ w.supported_by_K_only * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.supported_by_K_only * w.root_threshold Y
  unit : ∀ P ∈ ω.S, w.gamma_existence_2 P 1 H ≠ 0
  house_bound_4 : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.root_threshold Y
  reduction_preserves_one : ∀ P ∈ ω.S, w.gamma_existence_2 P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  bezout_trivial_for_radical : ∀ P ∈ ω.S, w.gamma_existence_2 P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem field_approximation_condition_field_sieve_construction.bounded_ideal_data_nonempty {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ} (h : w.field_approximation_condition_field_sieve_construction ω Y ζ) :
    Nonempty (w.bounded_ideal_data ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, h_next_component, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, h_next_component,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def field_approximation_condition_field_sieve_construction.choose_bounded_ideal_data {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ} (h : w.field_approximation_condition_field_sieve_construction ω Y ζ) : w.bounded_ideal_data ω Y ζ :=
  Classical.choice (field_approximation_condition_field_sieve_construction.bounded_ideal_data_nonempty w h)

namespace bounded_ideal_data
variable {w} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ} (T : w.bounded_ideal_data ω Y ζ)

theorem exists_crt_equiv (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.scaled_count Y N') ≃ uniform_ball w.D (Y * N'), ∀ a a' x x',
      inv_apply_2 (w.ext_galois_basis β) (ψ (a, x)) - inv_apply_2 (w.ext_galois_basis β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.ext_galois_basis β
  let f : uniform_ball w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (inv_apply_2 b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have infimum_related_value : ∀ s t : 𝓞 L, basis_repr_to_zmod b (Y * N') s = basis_repr_to_zmod b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← coeff_eq_zero_iff_dvd b, ← encode_hom_coe_apply, map_sub, encode_hom_coe_apply, encode_hom_coe_apply, h, sub_self]
  have bound_add_diophantine_approximation_bounds_7 : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply infimum_related_value
    rw [encode_additive, coeff_reduction_divisor, coeff_reduction_divisor, coeff_reduction_divisor]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨basis_repr_to_zmod b (Y * N') t, infimum_related_value _ _ (coeff_reduction_divisor b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → uniform_ball w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← bound_add_diophantine_approximation_bounds_7, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : uniform_ball w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [bound_add_diophantine_approximation_bounds_7, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ uniform_ball w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have h_support_finite_2 : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [h_support_finite_2]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have h_poly_ineq_2 : Nat.card (uniform_ball w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.scaled_count Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, h_support_finite_2, h_poly_ineq_2] at h
    unfold scaled_count
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.scaled_count Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let teichmuller_lift_one_teichmuller_lift_aggregation : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, h_support_finite_2, Nat.card_zmod])
  let derivation_mul_valuation_bound_valuation_quadratic_form_bounds : K ≃ ZMod (w.scaled_count Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(teichmuller_lift_one_teichmuller_lift_aggregation.prodCongr derivation_mul_valuation_bound_valuation_quadratic_form_bounds).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (teichmuller_lift_one_teichmuller_lift_aggregation.symm a) + (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.symm x).1) = f (s (teichmuller_lift_one_teichmuller_lift_aggregation.symm a') + (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def min_gap_nnreal (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.scaled_count Y N') ≃ uniform_ball w.D (Y * N') :=
  (T.exists_crt_equiv β N').choose

def crt_index_first (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : saturation_set → uniform_ball w.D (Y * N') :=
  fun o => T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis (w.scaled_count Y N') 1 o)

def crt_index_second (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : saturation_set → uniform_ball w.D (Y * N') :=
  fun o => T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis (w.scaled_count Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : saturation_set → 𝓞 L := w.twisted_module_map β (T.crt_index_first β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : saturation_set → 𝓞 L := w.twisted_module_map β (T.crt_index_second β N')

open Classical in
def local_index_type (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : saturation_set → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def negated_fin_embedding (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def shifted_family (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : saturation_set → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.local_index_type β N' o

def OpSubgroupStructure (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : saturation_set → ℤ := fun o =>
  ring_of_integers_embedding L (T.shifted_family β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → saturation_set → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end bounded_ideal_data

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
