module
public import Proofs.integrality_degree_monotone_2
public import Proofs.maps_to_ring_hom

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

open MvPolynomial Matrix bounded_height_framework.V.algebraic_independence_bounding

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def eval_base {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {τ : Type} [DecidableEq τ]

def linear_entry_poly (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem cone_relation_eval_eq {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (eval_base x v) (linear_entry_poly 𝓗 a t e e') = 𝓗.swap_properties x a (v t) e e' := by
  simp [linear_entry_poly, cone_polynomial_data.swap_properties, eval_base, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (exponential_nilpotent : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def matrix_entry_poly (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := linear_entry_poly 𝓗 a₀ q.1 (E₀ j) q.2

def derivative_poly (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def base_determinant_poly : MvPolynomial (Base 𝒞 τ) ℤ := (submatrix_from_sigma (matrix_entry_poly 𝓗 a₀ E₀) col σ).det

def extended_determinant_poly (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ) (fun i => derivative_poly 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev diophantine_approximation_bounds (𝓗 : cone_polynomial_data 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def numerator_poly_cone_polynomials_valuations : diophantine_approximation_bounds 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * extended_determinant_poly 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def denominator_poly_cone_polynomials_valuations : diophantine_approximation_bounds 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => base_determinant_poly 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => base_determinant_poly 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (exponential_nilpotent c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def rational_map {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ diophantine_approximation_bounds 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (numerator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ j) / aeval w₀ (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T exponential_nilpotent α f j)

theorem matrix_entry_eval_commutes {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) =
      cofactor_expansion_entry (fun j q => aeval w₀ (matrix_entry_poly 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using entry_map_commutes_with_construction (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (matrix_entry_poly 𝓗 a₀ E₀)
    col σ i j

theorem aeval_of_determinant_matrix {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) = (submatrix_from_sigma (fun j q => aeval w₀ (matrix_entry_poly 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [base_determinant_poly]
  simpa using det_map_commutes_with_construction (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (matrix_entry_poly 𝓗 a₀ E₀)
    col σ

def cone_target_map (E : alg_indep_data_algebraic_independence_bounding) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (shift_deriv : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (exponential_nilpotent : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.is_open_point w) (house_one_le_one_house_function_and_theta_polynomials : w (.inl a₀) = 1) (h_generic : ∀ t, w (.inl (T t)) = E.y t)
    (h_matrix_identity_2 : ∀ t t', shift_deriv t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (eval_base w fun t l => shift_deriv t (w l)) (base_determinant_poly 𝓗 a₀ E₀ col σ) ≠ 0)
    (existence_of_differentiable_determinant_function : ∀ i q, ∑ j, aeval (eval_base w fun t l => shift_deriv t (w l)) (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) *
      aeval (eval_base w fun t l => shift_deriv t (w l)) (matrix_entry_poly 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (exponential_nilpotent c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (exponential_nilpotent c)) ≠ 0) :
    cone_lift_data 𝓗 σ (rational_map 𝓗 a₀ E₀ col σ T exponential_nilpotent α f (eval_base w fun t l => shift_deriv t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, unit_in_subring_closure_admissible_structure_main_existence _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (eval_base w fun s l => shift_deriv s (w l)) 1 / aeval (eval_base w fun s l => shift_deriv s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, shift_deriv t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := bounded_height_framework.V.height_bound_system.pair_nonvanishing_indexed_family.derivation_aeval_two_var (shift_deriv t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨exponential_nilpotent c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact h_generic t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (eval_base w fun s l => shift_deriv s (w l)) 1 / aeval (eval_base w fun s l => shift_deriv s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (exponential_nilpotent c))) = _
      have hF : ((eval_base w fun s l => shift_deriv s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact h_generic t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (exponential_nilpotent c)) * shift_deriv t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (exponential_nilpotent c)) = 0
      have h := bounded_height_framework.V.height_bound_system.pair_nonvanishing_indexed_family.derivation_aeval_two_var (shift_deriv t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (exponential_nilpotent c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, h_matrix_identity_2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, house_one_le_one_house_function_and_theta_polynomials, fun i t e => ?_⟩
    show ∑ j, aeval (eval_base w fun s l => shift_deriv s (w l)) (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) / aeval (eval_base w fun s l => shift_deriv s (w l)) (base_determinant_poly 𝓗 a₀ E₀ col σ) *
      𝓗.swap_properties w a₀ (fun l => shift_deriv t (w l)) (E₀ j) e = 0
    have h_lift_preserves_pair : ∀ j, 𝓗.swap_properties w a₀ (fun l => shift_deriv t (w l)) (E₀ j) e = aeval (eval_base w fun s l => shift_deriv s (w l)) (matrix_entry_poly 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (cone_relation_eval_eq 𝓗 w (fun s l => shift_deriv s (w l)) a₀ t (E₀ j) e).symm
    simp only [h_lift_preserves_pair, div_mul_eq_mul_div, ← Finset.sum_div, existence_of_differentiable_determinant_function, zero_div]
  split i i' := by
    show aeval (eval_base w fun s l => shift_deriv s (w l)) (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (eval_base w fun s l => shift_deriv s (w l)) (base_determinant_poly 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [cofactor_expansion_entry, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [base_determinant_poly] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (eval_base w fun s l => shift_deriv s (w l)) (rename Sum.inl (𝓗.D E₀) * extended_determinant_poly 𝓗 a₀ E₀ col σ I) /
      aeval (eval_base w fun s l => shift_deriv s (w l)) (base_determinant_poly 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (eval_base w fun s l => shift_deriv s (w l))
        (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) / aeval (eval_base w fun s l => shift_deriv s (w l)) (base_determinant_poly 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.embed_option_sigma w E₀ (I i) j) a (σ b)).det
    have sup_tangent_det_pos : aeval (eval_base w fun s l => shift_deriv s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (eval_base w fun s l => shift_deriv s (w l)) (extended_determinant_poly 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (eval_base w fun s l => shift_deriv s (w l)) (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.embed_option_sigma w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (eval_base w fun s l => shift_deriv s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ)
          (fun i => derivative_poly 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [extended_determinant_poly, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, derivative_poly,
          cone_polynomial_data.embed_option_sigma, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, sup_tangent_det_pos, hN, ← det_column_scaling_identity σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (eval_base w fun s l => shift_deriv s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (eval_base w fun s l => shift_deriv s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4
