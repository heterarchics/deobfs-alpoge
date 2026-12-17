module
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField

private theorem fractional_ideal_eq_of_coord_and_coeff_eq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : transcendence_basis_data_gaussian_theta_transformations L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.eval_2 = m.eval_2 := by
  simp only [transcendence_basis_data_gaussian_theta_transformations.eval_2, hc, hf]

private theorem fractional_ideal_smul_of_coord_and_coeff {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : transcendence_basis_data_gaussian_theta_transformations L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.eval_2 = b • m.eval_2 := by
  simp only [transcendence_basis_data_gaussian_theta_transformations.eval_2, hc, hf, mul_smul]

private theorem ring_endomorphism_number_field_bijective {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem lift_group_action_through_injection {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
    (Γ : E' ≃+* E') (hΓ : ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')) :
    ∃ γ : L ≃+* L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose f hf using hΓ
  have inj := (algebraMap L E').injective
  let F : L →+* L :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  exact ⟨RingEquiv.ofBijective F (ring_endomorphism_number_field_bijective F), fun a => (hf a).symm⟩

private theorem extend_algebra_map {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def fractional_ideal_adjoin_element {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : transcendence_basis_data_gaussian_theta_transformations K E g) (b : E) (hb : b ≠ 0) : transcendence_basis_data_gaussian_theta_transformations K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  fg_property := m.fg_property.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
  isFractionRing := by
    have := m.isFractionRing
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) z
    exact ⟨Subalgebra.inclusion le_sup_left x, Subalgebra.inclusion le_sup_left y, rfl⟩
  coord j := Subalgebra.inclusion le_sup_left (m.coord j)
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := ⟨b * m.coeff, mul_mem (le_sup_right (a := m.ring)
    (Algebra.subset_adjoin (Set.mem_singleton b))) (le_sup_left (b := Algebra.adjoin K {b})
    m.coeff.2)⟩
  coeff_ne_zero := by
    intro h
    have h' : b * (m.coeff : E) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hb h''
    · exact m.coeff_ne_zero (Subtype.ext h'')

private theorem gamma_inverse_scalar_in_base_field {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (h_one_le_mul : coordinate_preservation_under_automorphism) (h_total_deg_zero : scalar_relation_preservation)
    (has_deriv_at_smul_single : ∀ m m' : transcendence_basis_data_gaussian_theta_transformations L E' g, m.analytic_extension_into_cone → m'.analytic_extension_into_cone →
      ∃ a : L, a ≠ 0 ∧ m.eval_2 = algebraMap L E' a • m'.eval_2)
    (m₀ : transcendence_basis_data_gaussian_theta_transformations K E g) (m₀' m₁ : transcendence_basis_data_gaussian_theta_transformations L E' g) (hm₁ : m₁.analytic_extension_into_cone)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.eval_2 ≠ 0) (group_convolution_form : m₀'.eval_2 = e • m₁.eval_2)
    (Γ : E' ≃+* E') (hΓ : galois_compatible_automorphism (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := lift_group_action_through_injection Γ hΓ.2
  obtain ⟨n₀, h_n_exists_2, h_n_bound_2, -⟩ := h_one_le_mul g L E' γ Γ hγ m₀'
  obtain ⟨n₁, h_n1_property, h_bound_56, h_last_25⟩ := h_one_le_mul g L E' γ Γ hγ m₁
  have hn₀ : n₀.eval_2 = m₀'.eval_2 :=
    fractional_ideal_eq_of_coord_and_coeff_eq (fun j => by rw [h_n_exists_2, hc, hΓ.1]) (by rw [h_n_bound_2, hf, hΓ.1])
  have hreg : n₁.analytic_extension_into_cone := fun s => by rw [h_last_25]; exact hm₁ _
  obtain ⟨κ, hκ, h_kappa_3⟩ := has_deriv_at_smul_single n₁ m₁ hreg hm₁
  have hconj := h_total_deg_zero g L E' γ Γ hγ m₀' m₁ n₀ n₁ e h_n_exists_2 h_n_bound_2 h_n1_property h_bound_56 group_convolution_form
  rw [hn₀, group_convolution_form, h_kappa_3, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have gamma_ne_zero_x : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem main_theorem_conjunction_of_height_prerequisites : morphism_lifting_height_conjunction := by
  intro hBC hCD h_one_le_mul hypothesis_var h_total_deg_zero g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp has_deriv_at_smul_single h_comp_intro ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, group_convolution_form⟩ := hypothesis_var g L E' m₀' m₁
  have h1 : m₁.eval_2 ≠ 0 := (hypothesis_var g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (gamma_inverse_scalar_in_base_field φ h_one_le_mul h_total_deg_zero has_deriv_at_smul_single m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 group_convolution_form)
  have corollary_Q : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := fractional_ideal_adjoin_element m₀ b corollary_Q
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have h_submodule_eq_pull : m'.eval_2 = algebraMap L E' l • m₁.eval_2 := by
    have h2 : m'.eval_2 = φ b • m₀'.eval_2 :=
      fractional_ideal_smul_of_coord_and_coeff (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, group_convolution_form, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.analytic_extension_into_cone := h_comp_intro m' m₁ l hl h_submodule_eq_pull hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := extend_algebra_map (L := L) t
  rw [← hs']
  exact hm' s

end bounded_height_framework_2.gaussian_theta_transformations
