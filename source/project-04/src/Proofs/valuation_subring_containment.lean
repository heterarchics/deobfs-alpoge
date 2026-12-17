module

public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem condition_monotone_in_set {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : tensor_exterior_power k K n m}
    (hω : is_expressible_over_set k n m S ω) : is_expressible_over_set k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private theorem ratio_belonging_to_valuation_subring (Y : presentation_data_descent_data_frobenius_lifting k K) (O : ValuationSubring K) :
    ∃ b, ∀ i, Y.x i / Y.x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  refine ⟨b, fun i => ?_⟩
  have hpos : 0 < O.valuation (Y.x b) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Y.x_ne b))
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb i (Finset.mem_univ i)

private theorem elements_of_set_belong_to_valuation_subring (Y : presentation_data_descent_data_frobenius_lifting k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (b : Fin (Y.M + 1)) (hb : ∀ i, Y.x i / Y.x b ∈ O) :
    ∀ y ∈ Y.invert_coordinate b, y ∈ O := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hb i
  | algebraMap a => exact hk a
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

private theorem exists_prime_spectrum_containment (Y : presentation_data_descent_data_frobenius_lifting k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) :
    ∃ b, ∃ q : PrimeSpectrum (Y.invert_coordinate b), Y.germ_image_set b q ⊆ O := by
  obtain ⟨b, hb⟩ := ratio_belonging_to_valuation_subring Y O
  have hc := elements_of_set_belong_to_valuation_subring Y O hk b hb
  let φ : Y.invert_coordinate b →+* O :=
    { toFun := fun s => ⟨s, hc s s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨b, ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.IsPrime.comap φ⟩, ?_⟩
  rintro y ⟨s, hs, hsy⟩
  have hu : IsUnit (φ s) := by
    by_contra h
    exact hs (Ideal.mem_comap.2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
  have theta_series_eq : (s : K) * (w : K) = 1 := congrArg Subtype.val hw
  have hy : y = (s : K) * y * (w : K) := by
    rw [mul_comm (s : K) y, mul_assoc, theta_series_eq, mul_one]
  rw [hy]
  exact O.mul_mem _ _ (hc _ hsy) w.2

theorem bounded_presentation_property_implies_global_condition : property_implies_kahler_differential_scheme_theory := by
  intro k K _ _ _ n Y ⟨pred_trace, m, ω, hind, hreg⟩
  refine ⟨pred_trace, m, ω, hind, fun i O hO => ?_⟩
  obtain ⟨b, q, hsub⟩ := exists_prime_spectrum_containment Y O hO.1
  exact condition_monotone_in_set hsub (hreg i b q)

end bounded_height_framework.V.extended_scheme_height_properties
