module
public import Proofs.prime_index_and_dual_height

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal
open Module

attribute [local irreducible] dual_min_weight dual_supremum_level

private theorem dual_field_extension_construction (hN : dual_product_inequality) (hb : algebraic_linear_independence) (hp : linear_disjointness_fubini) (hC : dual_map_properties) {E : Bool → Type}
    [∀ b, Field (E b)] [∀ b, Algebra dual_algebraic_closure_Q (E b)] {Ψ : Type} [Field Ψ] [Algebra dual_algebraic_closure_Q Ψ] {g : ℕ}
    (ι : ∀ j : Bool × Fin 4, E j.1 →ₐ[dual_algebraic_closure_Q] Ψ) (ind : modular_pairing_condition ι)
    (top : IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (ι j)) = ⊤) (φ : ∀ b, E b) (x : ∀ b, Fin g → E b)
    (s : ∀ b, dual_height_scaling_characterization (φ b) (x b)) (n : ℕ)
    (loc : ∀ t : ultrametric_data, t.v n * dual_supremum_level t (φ true) (x true) ≤ dual_supremum_level t (φ false) (x false))
    (arch : ∀ σ : dual_algebraic_closure_Q →+* ℂ, dual_min_weight σ (φ false) (x false) = (n ^ 2 : ℕ) * dual_min_weight σ (φ true) (x true)) :
    ∃ (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ), is_integral_over_adjoin φ₁ x₁ ∧ lattice_matrix_approximation φ₁ x₁ ∧
      (∀ t : ultrametric_data, t.v (n ^ 4) * dual_supremum_level t φ₁ x₁ ≤ dual_supremum_level t (φ false) (x false) ^ 8) ∧ ∀ σ : dual_algebraic_closure_Q →+* ℂ,
        (‖σ (n ^ 4)‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ₁ x₁ ≤ dual_min_weight σ (φ false) (x false) ^ 8 := by
  have e : Fin (8 * g) ≃ (Bool × Fin 4) × Fin g := Fintype.equivOfCardEq (by simp)
  have hb' := fun j : Bool × Fin 4 => (s j.1).1.1
  have hz := fun j : Bool × Fin 4 => (s j.1).1.2.1
  have prod := fun σ => hp _ _ Ψ ι g _ e _ _ ind top hb' hz σ fun j => ((s j.1).1.2.2 σ).2
  have quadratic_distance_inequality_spec : ∀ a : ℝ≥0∞, a ^ 8 = a ^ 4 * a ^ 4 := fun a => pow_add a 4 4
  have four : ∀ f : Bool → ℝ≥0∞, ∏ j : Bool × Fin 4, f j.1 = f true ^ 4 * f false ^ 4 := fun f => by
    simp [Fintype.prod_prod_type]
  have basis := hb _ _ Ψ ι g _ e _ _ ind top hb' hz
  have cover := hC.2 _ _ Ψ ι g _ e _ _ ind top hb' hz fun j => (s j.1).2.1
  have ne : ∏ j, ι j (φ j.1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by simpa using hz j
  refine ⟨_, _, ⟨basis, ne, fun σ => ?_⟩, cover, fun t => ?_, fun σ => le_of_eq ?_⟩
  · rw [prod]
    exact ⟨pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => ((s j.1).1.2.2 σ).1.ne'),
      ENNReal.prod_lt_top fun j _ => ((s j.1).1.2.2 σ).2⟩
  · refine (mul_le_mul_right (hN _ _ Ψ ι g _ e t (fun j => φ j.1) _ hb') _).trans ?_
    rw [four fun b => dual_supremum_level t (φ b) (x b), map_pow, ENNReal.coe_pow, ← mul_assoc, ← mul_pow, quadratic_distance_inequality_spec]
    exact mul_le_mul_left (pow_le_pow_left' (loc t) 4) _
  · rw [prod, four fun b => dual_min_weight σ (φ b) (x b), arch, map_pow, map_natCast, nnnorm_pow, Complex.nnnorm_natCast]
    push_cast
    ring

public theorem dual_main_proposition_dual_space_heights_3 : dual_prop_g_dual_space_heights_4 := by
  intro hN hA hF hD hf hb hp hC hE hG hL hν hΛ hV hΨ ⟨M₀, structure_hypothesis, hω⟩ hS _ g m R hR K _ _ A a τ u W T hg hm inverse_complexity_factor hτ hW hu hT
  have hM : 0 < 2 * m * M₀ g := by have := structure_hypothesis g; positivity
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : Even (2 * m * M₀ g) := ((even_two.mul_right m).mul_right _)
  have half_rank : m ∣ 2 * m * M₀ g := (dvd_mul_left m 2).mul_right _
  have matrix_fderiv : M₀ g ∣ 2 * m * M₀ g := dvd_mul_left _ _
  generalize 2 * m * M₀ g = M at hM derivation_mul_valuation_bound_valuation_quadratic_form_bounds half_rank matrix_fderiv
  have : NeZero (M ^ 2) := ⟨by positivity⟩
  obtain ⟨E, _, _, x, hx⟩ := hE g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ
  obtain ⟨Ψ, _, _, x', hx'⟩ := hE _ R hR W inverse_complexity_factor hW
  obtain ⟨Θ, hΘ⟩ := hG g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx
  obtain ⟨ν, obtain_nu⟩ := hν g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx Θ hΘ
  obtain ⟨φ₀, x₀, sp⟩ := hω g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx hg matrix_fderiv
  obtain ⟨G, G', p, g_bound, h_g_exists_4⟩ := hΛ g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx Θ u.ker hΘ hu.low fun z ⟨n, hn⟩ => hu.high z (by
    obtain ⟨k, rfl⟩ := half_rank
    exact ⟨fun j => k * n j, by simp [hn, mul_assoc]⟩)
  obtain ⟨fix, deg⟩ := hF E _ Θ
  obtain ⟨le, card⟩ := (hA E _ Θ).2.2.1 G G' p
  let Γ : Bool → AddSubgroup (iterate_bound_arithmetic g M) := fun b => bif b then G' else G
  choose F f using fun b => fix (Γ b)
  choose k hk using fun b => alg_hom_factorization_through_range (F b).val ν fun y => (f b _).2 fun c _ => obtain_nu c y
  have s := fun b => hS E (F b) (k b) (F b).val g φ₀ x₀ sp
  obtain ⟨i, hi⟩ := alg_hom_factorization_through_range (F false).val (F true).val fun y =>
    (f false _).2 fun c hc => (f true _).1 ⟨y, rfl⟩ c ((p.1.trans le) hc)
  algebraize [(i : F true →+* F false)]
  have := IsScalarTower.of_algebraMap_eq (R := dual_algebraic_closure_Q) (S := F true) (A := F false) fun c => (i.commutes c).symm
  have integrable_fderiv_smul : ∀ y, algebraMap (F true) (F false) (k true y) = k false y := fun y =>
    Subtype.ext ((hi _).trans ((hk true y).trans (hk false y).symm))
  have algebra_map_compat : algebraMap (F true) (F false) ∘ k true ∘ x₀ = k false ∘ x₀ := funext fun j => integrable_fderiv_smul _
  obtain ⟨fin, d, -⟩ := deg (F true) (F false) G G' (F false).val (F true).val (p.1.trans le) (f false) (f true) hi
  have d' : finrank (F true) (F false) = G.relIndex Θ.H₀ ^ 2 := by
    refine d.trans (mul_right_cancel₀ (Nat.card_pos (α := G)).ne' (.trans ?_ card))
    rw [← AddSubgroup.relIndex_bot_left, ← AddSubgroup.relIndex_bot_left, mul_comm,
      AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le (p.1.trans le)]
  have loc := fun s => hD E _ Θ (hL g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx Θ hΘ) (F true) (F false) G G' (F false).val (F true).val s g
    (k true φ₀) (k true ∘ x₀) p (f false) (f true) hi
  have arch := (hf (F true) (F false) g _ _ fin (s true).1.1 (s true).1.2.1).2
  rw [integrable_fderiv_smul, algebra_map_compat] at loc arch
  obtain ⟨ψ, hψ⟩ := hV g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx Θ K A a m u G (F false) (F false).val hΘ hu half_rank g_bound (f false)
  obtain ⟨ι, ind, top⟩ := hΨ g M hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx Θ (Bool × Fin 4)
    (fun j => bif j.1 then integer_symplectic_pairing τ u.ker else (· ∈ u.ker)) (fun j => Γ j.1) (fun j => F j.1) _ R hR W T Ψ x' hΘ
    (by rintro ⟨_ | _, _⟩; exacts [g_bound, h_g_exists_4]) (fun j => f j.1) inverse_complexity_factor hW hx' fun z => (hT z).trans
      ⟨by rintro h ⟨_ | _, j⟩; exacts [(h j).1, (h j).2], fun h j => ⟨h (false, j), h (true, j)⟩⟩
  obtain ⟨φ₁, x₁, h⟩ := dual_field_extension_construction hN hb hp hC (E := fun b => F b) ι ind top (fun b => k b φ₀) (fun b => k b ∘ x₀) s
    (G.relIndex Θ.H₀) loc fun σ => by rw [arch, d']
  exact ⟨F false, Ψ, _, _, _, _, ψ, _, _, x', φ₁, x₁, _, hψ, s false, hx', h.1, h.2.1,
    pow_ne_zero _ (Nat.cast_ne_zero.2 AddSubgroup.index_ne_zero_of_finite), h.2.2⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
