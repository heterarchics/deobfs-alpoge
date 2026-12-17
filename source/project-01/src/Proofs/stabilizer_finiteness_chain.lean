import Proofs.diophantine_implication_chains
import Proofs.galois_gl_entry_ratios
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open MvPolynomial derivation_frame_existence.galois_matrix_integrality
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem implication_chain_main_implication_chain_4_3 : base_hypotheses_bundle → stabilizer_finiteness_condition → valuation_galois_twist_scalar_condition → finite_classification_over_K_condition := by
  intro o sf is s N n d a b K Ω _ _ _ _ _ T F₀ a0 sum_is_type_fn f₀
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have term_mul := fun F => (o.matrix_substitution_polynomial s N Ω F).2.1
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have term_inv : ∀ g h : GL (Fin N) Ω, matrix_substitution_polynomial g.val E = matrix_substitution_polynomial h.val E → matrix_substitution_polynomial (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← term_mul, e, term_mul, Units.mul_inv, (o.matrix_substitution_polynomial s N Ω E).1]
  let A : Subgroup (GL (Fin N) Ω) := .ofDiv {g | matrix_substitution_polynomial g.val E = E} ⟨1, (o.matrix_substitution_polynomial s N Ω E).1⟩ fun g a h b => term_inv g h (Eq.trans a (Eq.symm b))
  have : Finite A := sf s N n d a b Ω E (by rw [hE]; exact ((o.h_invariance_props s N n d a b K F₀).2 Ω _).2 f₀.1)
  obtain ⟨S, hS⟩ : ∃ S : Set (approximate_eigen_valuation s N K), ∀ F, F ∈ S ↔ valuation_scaled_gl_equivalence n d a b T F ∧ ∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = matrix_substitution_polynomial g.val (map (algebraMap K Ω) F₀) :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  choose! g hg using fun F m => ((hS F).1 m).2
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : approximate_eigen_valuation s N K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, map_subst_x σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => term_inv _ _ (by
    have := ((o.matrix_substitution_polynomial s N Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := sum_is_type_fn Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (T.finite_toSet.insert _)
  obtain ⟨t, l, f, q⟩ := galois_gl_finite_fiber.fin S g c M fun F m i j i' j' => hM _ (galois_gl_finite_fiber.degree_2 (c F m) i j i' j') fun O p σ I => by
    have u := (O.valuation_le_one_iff _).2 (p _ (Set.mem_insert _ _))
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')))] at u
    obtain ⟨ζ, e⟩ := is s N n d a b K Ω T F₀ F (g F) O σ (Nat.card A) a0 f₀ ((hS F).1 m).1 (hg F m) (fun t v => p t (Set.mem_insert_of_mem _ v)) I
      (((O.valuation_le_one_iff _).2 (natCast_mem O _)).antisymm u) ((Units.val_pow_eq_pow_val (map_subst_x σ (g F) * (g F)⁻¹) _).symm.trans
        (congrArg Units.val (show (map_subst_x σ (g F) * (g F)⁻¹) ^ Nat.card A = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, c F m σ⟩ : A))))))
    exact galois_gl_finite_fiber.ratio_in_field e i j i' j'
  refine ⟨f.toFinset, fun F f₁ h₁ => ?_⟩
  have m := (hS F).2 ⟨f₁, h₁⟩
  obtain ⟨F₁, m₁, γ, μ, e⟩ := q F m
  obtain ⟨nat_index_eq, -, -, -, pair_two_eq_add⟩ := (o.matrix_substitution_polynomial s N K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)
  have k : map (algebraMap K Ω) F = C (μ ^ ((s + 1) * d)) * map (algebraMap K Ω) (matrix_substitution_polynomial γ.val F₁) := by
    rw [nat_index_eq, ← ((o.matrix_substitution_polynomial s N Ω _).2.2.2.1 d (pair_two_eq_add d ((hS F₁).1 (l m₁)).1.1.additive_map_vanishes_on_closure)).2.1, hg F m, hg F₁ (l m₁), term_mul, e]
  obtain ⟨α, α0⟩ := exists_coeff_ne_zero f₁.1.ne
  have pair_three_eq_mul := congrArg (fun P : approximate_eigen_valuation s N Ω => P.coeff α) k
  simp only [coeff_C_mul, coeff_map] at pair_three_eq_mul
  have n0 := right_ne_zero_of_mul (pair_three_eq_mul.symm.trans_ne ((map_ne_zero _).2 α0))
  rw [← (div_eq_iff n0).2 pair_three_eq_mul, ← map_div₀, ← map_C, ← map_mul] at k
  obtain ⟨u, exists_derivative_operator⟩ : ∃ u : Kˣ, F = C (u : K) * matrix_substitution_polynomial γ.val F₁ := ⟨.mk0 _ (div_ne_zero α0 ((map_ne_zero _).1 n0)), map_injective _ (algebraMap K Ω).injective k⟩
  refine ⟨u⁻¹, γ⁻¹, ?_⟩
  rw [exists_derivative_operator, (o.matrix_substitution_polynomial s N K _).2.2.1, (o.matrix_substitution_polynomial s N K F₁).2.1, Units.mul_inv, (o.matrix_substitution_polynomial s N K F₁).1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact f.mem_toFinset.2 m₁

end ideal_saturation_main_theorems.D
