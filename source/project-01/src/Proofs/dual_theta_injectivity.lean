module
public import Proofs.dual_valuation_props
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_theta_injectivity
open Module

variable {g M : ℕ}

theorem additive_galois_character_theta_congruence_2 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    affine_transform τ (q + q') = affine_transform τ q + affine_transform τ q' := by
  simp only [affine_transform, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def integer_lift_of_valued_vector (a : bounded_by_iterate_transcendence_lift_instances g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem dual_zmod_cast_eq_self [NeZero (M ^ 2)] (a : bounded_by_iterate_transcendence_lift_instances g M) : (fun j => ((integer_lift_of_valued_vector a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [integer_lift_of_valued_vector]

section Group
variable {E H : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] (Θ : galois_module_structure_dual_space_heights E H)

theorem theta_t_zero_eq_one (y : E) : Θ.t 0 y = y := by
  have h := Θ.moderate_growth_add 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem theta_t_injective_theta_image_subgroup {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.moderate_growth_add b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem dual_implication_chain_public : dual_implication_to_galois_characterization := by
  classical
  intro h_norm_bound_6 _ h_approximation_2 _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz row_op_closed
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have omega1_relation : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, norm_bound_exp, -, -⟩ := h_approximation_2 g M hM τ hEven hτ E x hx z ev hz
  have hw : theta_evaluation_condition τ x w ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev) := (norm_bound_exp σ w).1 row_op_closed
  obtain ⟨h_existence, -, h_periodic_2, -⟩ := h_approximation_2 g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[dual_algebraic_closure_Q] E) := by
      obtain ⟨transcendence_lift_instance, h_fiber_product⟩ := h_norm_bound_6 E (bounded_by_iterate_transcendence_lift_instances g M) Θ
      obtain ⟨Fg, hFg⟩ := transcendence_lift_instance G
      have fiber_product_construction : Θ.galois_fixed_field_characterization ⊥ (AlgHom.id dual_algebraic_closure_Q E) := fun y => by simp [theta_t_zero_eq_one]
      obtain ⟨_, hrank, -⟩ := h_fiber_product Fg E ⊥ G (AlgHom.id dual_algebraic_closure_Q E) Fg.val bot_le fiber_product_construction hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let identity_germ : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra kernel_nonzero
      push_neg at kernel_nonzero
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (identity_germ a)
      have key : ∀ a : G, ρ ≠ ι.comp (identity_germ a) := fun a h => kernel_nonzero a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (theta_t_injective_theta_image_subgroup Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have ratio_le_sum_cross := hT.value (integer_lift_of_valued_vector a) z ev hz
    rw [dual_zmod_cast_eq_self, ← ha] at ratio_le_sum_cross
    obtain ⟨m, hm⟩ := (h_periodic_2 _).1 ratio_le_sum_cross
    refine (hR (w - z)).2 ⟨fun j => integer_lift_of_valued_vector a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = affine_transform τ (fun j => (integer_lift_of_valued_vector a j : ℚ) / M) + affine_transform τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← additive_galois_character_theta_congruence_2]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [integer_lift_of_valued_vector, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, cont_diff_composed⟩ := (hR (w - z)).1 hΛ
    have ratio_le_sum_cross := hT.value n z ev hz
    have hzw : z + affine_transform τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at ratio_le_sum_cross
    have h := DFunLike.congr_fun (h_existence _ ratio_le_sum_cross) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ cont_diff_composed] at h
    exact h.symm

end dual_theta_injectivity
end bounded_height_framework_2.gaussian_theta_transformations.Dual
