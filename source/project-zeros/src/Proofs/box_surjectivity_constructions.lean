module

public import Proofs.box_zmod_equidistribution

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def finite_sum_fold {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ :=
  (Finset.univ.toList.map F).foldr add zero_2

private theorem composed_with_equiv {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : uniform_fiber_cardinality f) (g : Δ ≃ Δ') : uniform_fiber_cardinality (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

private theorem surjective_add_hom_satisfies {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : uniform_fiber_cardinality f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem box_projection_surjective_box_surjectivity_constructions {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    uniform_fiber_cardinality (proj (Q := Q) α) := by
  show uniform_fiber_cardinality (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine surjective_add_hom_satisfies _ fun c => ⟨Pi.single α c, by simp⟩

def lifted_coordinate_map {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.rescale_modulus a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.lifted_coordinate a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem lifted_coordinate_surjective {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q) (π : Pl) : uniform_fiber_cardinality (lifted_coordinate_map e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.rescale_modulus a Q (e.lo π) = Q (e.lo π) / a := by simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.lo]
  have bound_monotone_exponent : e.rescale_modulus a Q (e.up π) = a * Q (e.up π) := by simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]
  have kernel_nonzero_2 : e.lo π ≠ e.up π := by simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have hdvd : a ∣ e.rescale_modulus a Q (e.up π) := bound_monotone_exponent ▸ dvd_mul_right a _
  let h : Box (e.rescale_modulus a Q) →+ ZMod (e.rescale_modulus a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.rescale_modulus a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.rescale_modulus a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.rescale_modulus a Q (e.up π))), ?_⟩
    simp [h, kernel_nonzero_2, kernel_nonzero_2.symm]
  let g_at_base : ZMod (e.rescale_modulus a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective g_at_base := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu boolean_component_weight
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [g_at_base, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.rescale_modulus a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective g_at_base := (Fintype.bijective_iff_injective_and_card g_at_base).2 ⟨hinj, hcard⟩
  have h_sum_elim_eq : lifted_coordinate_map e (Q := Q) a π = Equiv.ofBijective g_at_base hbij ∘ h := by
    funext X
    simp only [lifted_coordinate_map, root_continuity_and_factorization.lifted_coordinate, Function.comp_apply, Equiv.ofBijective_apply, g_at_base, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [h_sum_elim_eq]
  exact composed_with_equiv (surjective_add_hom_satisfies h hs) _

def encoding_sum_construction {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q) (J' : ∀ α, approximation_data_field_sieve_construction w (ZMod (e.rescale_modulus a Q α)))
    (h_approx_cond_12 : ∀ π, approximation_data_field_sieve_construction w (ZMod (Q (e.lo π)))) : approximation_data_field_sieve_construction w (Box (e.rescale_modulus a Q)) :=
  add (finite_sum_fold fun π => add (preimage_2 (proj (e.up π)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.up π)))
      (preimage_2 (lifted_coordinate_map e a π) (lifted_coordinate_surjective e ha π) (h_approx_cond_12 π)))
    (finite_sum_fold fun i => preimage_2 (proj (e (Sum.inr i))) (box_projection_surjective_box_surjectivity_constructions _) (J' (e (Sum.inr i))))

open Classical in
def main_density_condition (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {k : ℕ} (ν : Fin k → ℤ) (a : ℕ) (wi : ℤ) (t : ℝ≥0)
    (sU antisymmetric_bilinear_form X Y : ℕ → ℝ → ℝ≥0) (δ₀ : ℝ) : Prop :=
  sc.ω.weight_exception_sum_bound (1 / 8) (fun P =>
    ∀ E₁ E₂ : product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (shifted_pair E₁ E₂) →
      (Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P)) → ((a : ℕ) : algebraic_closure_zmod P) ≠ 0 →
      (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : algebraic_closure_zmod P) ≠ 0) →
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
        (∀ v, z (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
          t • (w.parallel_set P sc.n sU (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
            w.parallel_set P sc.n antisymmetric_bilinear_form E₂)) →
        dist (((k : ℝ≥0) * t)⁻¹ • limit_of_frobenius_twists (P : ℕ)
            (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
            ((((wi : ℤ) : algebraic_closure_zmod P) + ((a : ℕ) : algebraic_closure_zmod P)⁻¹ : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
          (w.parallel_set P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
              (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.parallel_set P sc.n Y E₂) ≤ δ₀)

end spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions
