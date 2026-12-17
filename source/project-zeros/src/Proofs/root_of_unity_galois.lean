import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.galois_group_cyclic_abelian

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma root_lifts_to_base_field {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {ξ : L} (hξ : ξ ^ n = 1) :
    ∃ c : K, algebraMap K L c = ξ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hξ
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

private lemma ratio_invariant_under_galois {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (σ : Gal(L/K)) {α β : L} (hα : α ≠ 0)
    (hβ : β ≠ 0) (h : α ^ n = β ^ n) : σ α / α = σ β / β := by
  have h1 : (β / α) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hβ)]
  obtain ⟨c, hc⟩ := root_lifts_to_base_field hn hζ h1
  have hc0 : algebraMap K L c ≠ 0 := by rw [hc]; exact div_ne_zero hβ hα
  have hb : β = α * algebraMap K L c := by rw [hc]; field_simp
  rw [hb, map_mul, AlgEquiv.commutes]
  field_simp

private lemma ratio_cocycle_identity_congruence_subgroups_and_frobenius {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (σ τ : Gal(L/K)) {α : L} (hα : α ≠ 0)
    {u : K} (hu : α ^ n = algebraMap K L u) :
    σ (τ α) / α = (σ α / α) * (τ α / α) := by
  have h1 : (τ α / α) ^ n = 1 := by
    rw [div_pow, ← map_pow, hu, AlgEquiv.commutes, div_self]
    rw [← hu]; exact pow_ne_zero _ hα
  obtain ⟨c, hc⟩ := root_lifts_to_base_field hn hζ h1
  have ht : τ α = α * algebraMap K L c := by rw [hc]; field_simp
  rw [ht, map_mul, AlgEquiv.commutes]
  field_simp

private lemma n_th_root_of_subgroup_closure {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ)
    (G : Set Kˣ) (hG : ∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) (b : Kˣ)
    (hb : b ∈ Subgroup.closure G) : ∃ α : L, α ^ n = algebraMap K L b := by
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact hG x hx
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a * c, by rw [mul_pow, ha, hc, Units.val_mul, map_mul]⟩
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a⁻¹, by rw [inv_pow, ha, Units.val_inv_eq_inv_val, map_inv₀]⟩

theorem card_char_group_le_finrank {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {G : Finset Kˣ} (h : kummer_generating_set K n L (G : Set Kˣ)) :
    Nat.card (Subgroup.closure (G : Set Kˣ) ⧸
      (nth_power_subgroup K n).subgroupOf (Subgroup.closure (G : Set Kˣ))) ≤ Module.finrank K L := by
  set B := Subgroup.closure (G : Set Kˣ) with b_def
  have bounded_integral_power_and_root : ∀ b : B, ∃ α : L, α ^ n = algebraMap K L (b : Kˣ) := fun b =>
    n_th_root_of_subgroup_closure n (G : Set Kˣ) h.1 b b.2
  let scaling_factor_existence : B → L := fun b => Classical.choose (bounded_integral_power_and_root b)
  have monic_root_height_bound : ∀ b : B, scaling_factor_existence b ^ n = algebraMap K L (b : Kˣ) := fun b => Classical.choose_spec (bounded_integral_power_and_root b)
  have h_sum_ne_zero_3 : ∀ b : B, scaling_factor_existence b ≠ 0 := by
    intro b hb
    have := monic_root_height_bound b
    rw [hb, zero_pow hn.ne'] at this
    exact (b : Kˣ).ne_zero ((algebraMap K L).injective (by rw [← this, map_zero]))
  let equiv_lift_commute : B → (Gal(L/K) →* Lˣ) := fun b =>
    { toFun := fun σ => Units.mk0 (σ (scaling_factor_existence b) / scaling_factor_existence b)
        (div_ne_zero ((map_ne_zero σ).mpr (h_sum_ne_zero_3 b)) (h_sum_ne_zero_3 b))
      map_one' := by
        ext
        simp [div_self (h_sum_ne_zero_3 b)]
      map_mul' := fun σ τ => by
        ext
        simp only [Units.val_mk0, Units.val_mul, AlgEquiv.mul_apply]
        exact ratio_cocycle_identity_congruence_subgroups_and_frobenius hn hζ σ τ (h_sum_ne_zero_3 b) (monic_root_height_bound b) }
  have phi_zero : ∀ b σ, ((equiv_lift_commute b σ : Lˣ) : L) = σ (scaling_factor_existence b) / scaling_factor_existence b := fun _ _ => rfl
  let Φ : B →* (Gal(L/K) →* Lˣ) :=
    { toFun := equiv_lift_commute
      map_one' := by
        ext σ
        rw [phi_zero, ratio_invariant_under_galois hn hζ σ (h_sum_ne_zero_3 1) one_ne_zero (by rw [monic_root_height_bound 1]; simp)]
        simp
      map_mul' := fun a b => by
        ext σ
        rw [MonoidHom.mul_apply, Units.val_mul, phi_zero, phi_zero, phi_zero,
          ratio_invariant_under_galois hn hζ σ (h_sum_ne_zero_3 (a * b)) (mul_ne_zero (h_sum_ne_zero_3 a) (h_sum_ne_zero_3 b))
            (by rw [monic_root_height_bound, mul_pow, monic_root_height_bound, monic_root_height_bound]; simp), map_mul]
        field_simp }
  have existence_of_differentiable_determinant_function : Φ.ker = (nth_power_subgroup K n).subgroupOf B := by
    ext b
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hb
      have hfix : ∀ σ : Gal(L/K), σ (scaling_factor_existence b) = scaling_factor_existence b := by
        intro σ
        have := congrArg (fun f : Gal(L/K) →* Lˣ => ((f σ : Lˣ) : L)) hb
        simp only [MonoidHom.one_apply, Units.val_one] at this
        exact (div_eq_one_iff_eq (h_sum_ne_zero_3 b)).mp this
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr hfix)
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact h_sum_ne_zero_3 b (by rw [← hx, map_zero])
      refine ⟨Units.mk0 x hx0, ?_⟩
      ext
      apply (algebraMap K L).injective
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hx]
      exact monic_root_height_bound b
    · rintro ⟨x, hx⟩
      ext σ
      show ((equiv_lift_commute b σ : Lˣ) : L) = ((1 : Lˣ) : L)
      have hx' : ((b : Kˣ) : K) = (x : K) ^ n := by
        rw [← hx]; simp
      rw [phi_zero, ratio_invariant_under_galois hn hζ σ (h_sum_ne_zero_3 b)
        ((map_ne_zero (algebraMap K L)).mpr x.ne_zero) (by rw [monic_root_height_bound, hx', map_pow]),
        AlgEquiv.commutes, div_self ((map_ne_zero (algebraMap K L)).mpr x.ne_zero)]
      simp
  have hab := galois_group_cyclic_and_abelian hn hζ h
  let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab.1 }
  have : NeZero n := ⟨hn.ne'⟩
  have hE : HasEnoughRootsOfUnity L n :=
    ⟨⟨algebraMap K L ζ, hζ.map_of_injective (algebraMap K L).injective⟩, inferInstance⟩
  have : HasEnoughRootsOfUnity L (Monoid.exponent Gal(L/K)) :=
    HasEnoughRootsOfUnity.of_dvd L (Monoid.exponent_dvd_of_forall_pow_eq_one hab.2)
  have hcard : Nat.card (Gal(L/K) →* Lˣ) = Module.finrank K L := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, IsGalois.card_aut_eq_finrank]
  have : Finite (Gal(L/K) →* Lˣ) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact Module.finrank_pos.ne'
  rw [← existence_of_differentiable_determinant_function, ← hcard]
  exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective Φ)

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
