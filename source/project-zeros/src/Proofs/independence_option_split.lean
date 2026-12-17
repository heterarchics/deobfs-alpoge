module
public import Proofs.zmod_crt_surjectivity
public import Proofs.zmod_gauss_sum

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def option_triple_case_map {ι : Type} (norm_sup exponential_growth_bounds_4 indexed_case : ℕ) : Option (Option ι) → ℕ
  | none => norm_sup
  | some none => exponential_growth_bounds_4
  | some (some _) => indexed_case

instance option_triple_map_nezero {ι : Type} {norm_sup exponential_growth_bounds_4 indexed_case : ℕ} [NeZero norm_sup] [NeZero exponential_growth_bounds_4] [NeZero indexed_case] :
    ∀ i : Option (Option ι), NeZero (option_triple_case_map norm_sup exponential_growth_bounds_4 indexed_case i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def option_option_case_split {D ι : Type} {norm_sup exponential_growth_bounds_4 indexed_case : ℕ} (U : product_finite_type → vec_mod_q D norm_sup) (Y : product_finite_type → vec_mod_q D exponential_growth_bounds_4) (T : ι → product_finite_type → vec_mod_q D indexed_case) :
    ∀ i : Option (Option ι), product_finite_type → vec_mod_q D (option_triple_case_map norm_sup exponential_growth_bounds_4 indexed_case i)
  | none => U
  | some none => Y
  | some (some z) => T z

def recursive_map_equiv (D ι : Type) (norm_sup exponential_growth_bounds_4 indexed_case : ℕ) :
    (vec_mod_q D norm_sup × vec_mod_q D exponential_growth_bounds_4 × (ι → vec_mod_q D indexed_case)) ≃ ∀ i : Option (Option ι), vec_mod_q D (option_triple_case_map norm_sup exponential_growth_bounds_4 indexed_case i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem indep_preserved_under_option_option_split {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {norm_sup exponential_growth_bounds_4 indexed_case : ℕ}
    [NeZero norm_sup] [NeZero exponential_growth_bounds_4] [NeZero indexed_case] (U : product_finite_type → vec_mod_q D norm_sup) (Y : product_finite_type → vec_mod_q D exponential_growth_bounds_4) (T : ι → product_finite_type → vec_mod_q D indexed_case)
    (h : uniform_random_variable fun ω => (U ω, Y ω, fun z => T z ω)) : uniform_random_variable fun ω i => option_option_case_split U Y T i ω := by
  have h' := indep_equiv_map h (recursive_map_equiv D ι norm_sup exponential_growth_bounds_4 indexed_case)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem zmod_cast_hom_reduction {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem indep_replace_first_component (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {w_field_2 param_b_n_k_product param_b_n_k_exp : ℕ}
    [NeZero w_field_2] [NeZero param_b_n_k_product] [NeZero param_b_n_k_exp] (X : product_finite_type → vec_mod_q E.w.D w_field_2) (Y : product_finite_type → vec_mod_q E.w.D param_b_n_k_product)
    (H H' : product_finite_type → vec_mod_q E.w.D param_b_n_k_exp) (T : ι → product_finite_type → vec_mod_q E.w.D param_b_n_k_product)
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    uniform_random_variable fun ω => (E.add_mod_q X Y ω, Y ω, fun z => T z ω) := by
  let e : ((vec_mod_q E.w.D w_field_2 × vec_mod_q E.w.D param_b_n_k_product × vec_mod_q E.w.D param_b_n_k_exp × (ι → vec_mod_q E.w.D param_b_n_k_product)) × vec_mod_q E.w.D param_b_n_k_exp) ≃
      ((vec_mod_q E.w.D w_field_2 × vec_mod_q E.w.D param_b_n_k_product × (ι → vec_mod_q E.w.D param_b_n_k_product)) × (vec_mod_q E.w.D param_b_n_k_exp × vec_mod_q E.w.D param_b_n_k_exp)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod w_field_2), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod w_field_2), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := indep_equiv_map hU e
  exact indep_fst (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem indep_with_derived_second_component (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    uniform_random_variable fun ω => (E.add_mod_q X Y ω,
      E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : product_finite_type → vec_mod_q E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, zmod_cast_hom_reduction d]
    abel
  let e₂ : ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, zmod_cast_hom_reduction d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := indep_equiv_map hU e₂
  have h₂ : uniform_random_variable fun ω => (E.add_mod_q X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    indep_fst (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := crt_uniqueness_and_surjectivity.surjectivity_preservation E r e (E.add_mod_q X Y) Y₀ H' T hasFDeriv_re_of_hasDerivAt h₂
  have hr : E.lift_mod_n r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have height_data_distance : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt
    have hres : E.lift_to_power r Y₀ = E.lift_to_power r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [cast_hom E r height_data_distance, cast_hom E r (height_data_distance.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.lift_to_power r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.lift_to_power r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end spectral_character_approximation.main_structure_spectral_character_approximation.option_independence

end
