import Proofs.ultrametric_valuation_bounds
import Proofs.theta_series_transcendence
import Proofs.galois_valuation_bounds_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ}

def orbit_embedding (o : optional_ordered_pair r) : Fin r → ℂ := fun j => (fin_enum_to_poly_ring o j : ℂ)
def cross_block_apply (T : triplet_structure (g + r)) (o : optional_ordered_pair r) : Fin g → ℂ := twist_unit T *ᵥ orbit_embedding o
def imag_det_def (S : triplet_structure r) (o : optional_ordered_pair r) : ℂ := orbit_embedding o ⬝ᵥ S *ᵥ orbit_embedding o / 2
def quadratic_form_bottom_block (T : triplet_structure (g + r)) (o : optional_ordered_pair r) : ℂ := imag_det_def (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) o

theorem product_upper_set {T : triplet_structure (g + r)} (h : T.IsSymm) (p : Fin g → ℂ) (q : Fin r → ℂ) :
    Fin.append p q ⬝ᵥ T *ᵥ Fin.append p q = p ⬝ᵥ delta_i T *ᵥ p + 2 * (p ⬝ᵥ twist_unit T *ᵥ q) +
      q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q := by
  have e : ∑ i, q i * ∑ j, T (Fin.natAdd g i) (Fin.castAdd r j) * p j =
      ∑ j, p j * ∑ i, T (Fin.castAdd r j) (Fin.natAdd g i) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h.apply (Fin.castAdd r j)]; ring
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib,
    delta_i, twist_unit, submatrix_apply, e]
  ring
theorem append_dot_append_zero (p b : Fin g → ℂ) (q : Fin r → ℂ) : Fin.append p q ⬝ᵥ Fin.append b 0 = p ⬝ᵥ b := by
  simp [dotProduct, Fin.sum_univ_add]
theorem term {T : triplet_structure (g + r)} (h : T.IsSymm) {u a b : Fin (g + r) → ℂ} {p a' b' : Fin g → ℂ} {q : Fin r → ℂ}
    (hu : u = Fin.append p q) (ha : a = Fin.append a' q) (hb : b = Fin.append b' 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (p ⬝ᵥ delta_i T *ᵥ p / 2 + p ⬝ᵥ (b' + twist_unit T *ᵥ q) - a' ⬝ᵥ b' / 2) *
      ex (q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q / 2) := by
  rw [hu, ha, hb, product_upper_set h, append_dot_append_zero, append_dot_append_zero, ← torus_fourier_theta_series.exp_addition_formula, dotProduct_add]
  congr 1
  ring
theorem co_gaussian_formula {T : triplet_structure (g + r)} (h : T.IsSymm) (o : optional_ordered_pair r) (c : separating_model_data g M) :
    theta_series_lie_algebra.co M T (o, c) = poly_size_bound M (delta_i T) c (cross_block_apply T o) * ex (quadratic_form_bottom_block T o) := by
  have e : ∀ j, -((o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0 : ℚ) : ℂ) = orbit_embedding o j := fun j => by
    rcases o with _ | p
    · simp [orbit_embedding, fin_enum_to_poly_ring]
    · simp only [orbit_embedding, fin_enum_to_poly_ring, Option.elim]
      split_ifs <;> simp
  rw [poly_size_bound, theta_series_height_bounds_and_theta_series_approximation, ← tsum_mul_right]
  refine tsum_congr fun n => term h (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, e,
      zero_add, Rat.cast_zero, Pi.zero_apply]
theorem differentiable_ultrametric_germ_davenport {τ : triplet_structure g} (h : τ ∈ symm_implies g) (c : separating_model_data g M) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => poly_size_bound M τ c (z + s • v) := by
  rw [compatible_complex_real_algebra_structure.scaled_eval_eq_normalized]
  exact compatible_complex_real_algebra_structure.theta_differentiable_in_z h _ z v
theorem co_none_eq {T : triplet_structure (g + r)} (h : T.IsSymm) (c : separating_model_data g M) : theta_series_lie_algebra.co M T (none, c) = rational_theta_series M (delta_i T) c := by
  have : orbit_embedding (none : optional_ordered_pair r) = 0 := funext fun _ => Rat.cast_zero
  rw [co_gaussian_formula h, quadratic_form_bottom_block, imag_det_def, cross_block_apply, this, mulVec_zero, mulVec_zero, dotProduct_zero, zero_div, torus_fourier_theta_series.complex_exponential_at_zero_equals_one, mul_one]
  simp only [poly_size_bound, theta_series_height_bounds_and_theta_series_approximation, add_zero]
  rfl

def perturbed_matrix (T Δ : triplet_structure (g + r)) (S : triplet_structure r) (s : ℂ) : triplet_structure (g + r) := T + s • Δ + s ^ 2 • corner_pair g S
theorem perturbed_at_zero (T Δ : triplet_structure (g + r)) (s : ℂ) : perturbed_matrix T Δ 0 s = T + s • Δ := by simp [perturbed_matrix, corner_pair]
theorem perturbed_at_one (T : triplet_structure (g + r)) (S : triplet_structure r) : perturbed_matrix T 0 S 1 = T + corner_pair g S := by simp [perturbed_matrix]
theorem perturbed_at_zero_s (T Δ : triplet_structure (g + r)) (S : triplet_structure r) : perturbed_matrix T Δ S 0 = T := by simp [perturbed_matrix]
theorem perturbed_co_factorization {T Δ : triplet_structure (g + r)} {S : triplet_structure r} (hT : T ∈ extended_siegel_domain g r) (hΔ : Δ.IsSymm) (h0 : delta_i Δ = 0) (hS : S.IsSymm) (s : ℂ) :
    perturbed_matrix T Δ S s ∈ extended_siegel_domain g r ∧ ∀ o (c : separating_model_data g M), theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c) =
      poly_size_bound M (delta_i T) c (cross_block_apply T o + s • cross_block_apply Δ o) * ex (quadratic_form_bottom_block T o + s * quadratic_form_bottom_block Δ o + s ^ 2 * imag_det_def S o) := by
  have a0 : (perturbed_matrix T Δ S s).IsSymm := (hT.1.add (hΔ.smul s)).add
    (((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _).smul _)
  have a1 : delta_i (perturbed_matrix T Δ S s) = delta_i T := by
    ext i j
    have : Δ (Fin.castAdd r i) (Fin.castAdd r j) = 0 := congrFun (congrFun h0 i) j
    simp [delta_i, perturbed_matrix, corner_pair, this]
  have a2 : twist_unit (perturbed_matrix T Δ S s) = twist_unit T + s • twist_unit Δ := by
    ext i j
    simp [twist_unit, perturbed_matrix, corner_pair]
  have a3 : (perturbed_matrix T Δ S s).submatrix (Fin.natAdd g) (Fin.natAdd g) = T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
      s • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + s ^ 2 • S := by
    ext i j
    simp [perturbed_matrix, corner_pair]
  refine ⟨⟨a0, (show delta_i _ ∈ symm_implies g from a1.symm ▸ hT.2)⟩, fun o c => ?_⟩
  rw [co_gaussian_formula a0, a1, cross_block_apply, a2, quadratic_form_bottom_block, a3]
  simp only [cross_block_apply, quadratic_form_bottom_block, imag_det_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

theorem exists_symmetric_matrix_for_orbit_form (a : optional_ordered_pair r → ℂ) (h : a none = 0) : ∃ S : triplet_structure r, S.IsSymm ∧ ∀ o, imag_det_def S o = a o := by
  let b : Fin r → Fin r → ℂ := fun i j => a (some ⟨(min i j, max i j), min_le_max⟩)
  have bs : ∀ i j, b j i = b i j := fun i j => congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
  refine ⟨Matrix.of fun i j => if i = j then 2 * b i i else b i j - b i i - b j j, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e]; rfl
    · simp only [transpose_apply, of_apply, if_neg e, if_neg (Ne.symm e), bs i j]
      ring
  rintro (_ | ⟨⟨i, j⟩, hij⟩)
  · rw [h, imag_det_def, show orbit_embedding (none : optional_ordered_pair r) = 0 from funext fun _ => Rat.cast_zero, zero_dotProduct, zero_div]
  have e0 : a (some ⟨(i, j), hij⟩) = b i j :=
    congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_eq_left hij).symm (max_eq_right hij).symm))
  rw [e0, imag_det_def]
  clear_value b
  by_cases e : i = j
  · subst e
    have : orbit_embedding (some ⟨(i, i), hij⟩) = Pi.single i 1 := funext fun l => by
      by_cases h : l = i <;> simp [orbit_embedding, fin_enum_to_poly_ring, h]
    rw [this]
    simp
  · have : orbit_embedding (some ⟨(i, j), hij⟩) = Pi.single i 1 + Pi.single j 1 := funext fun l => by
      by_cases h : l = i <;> by_cases h' : l = j <;> simp_all [orbit_embedding, fin_enum_to_poly_ring]
    rw [this]
    simp only [mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, Pi.add_apply, col_apply, of_apply, one_mul,
      if_true, if_neg e, if_neg (Ne.symm e), bs i j]
    ring

section line
variable {τ : triplet_structure g} (h : τ ∈ symm_implies g) {c₁ : separating_model_data g M} (z v : Fin g → ℂ)
def cone_pullback_descent (M : ℕ) (τ : triplet_structure g) (c : separating_model_data g M) (z v : Fin g → ℂ) : ℂ → ℂ := logDeriv fun s : ℂ => poly_size_bound M τ c (z + s • v)
include h
theorem theta_quotient_has_deriv_at_point {s : ℂ} (h0 : poly_size_bound M τ c₁ (z + s • v) ≠ 0) (e : separating_model_data g M) :
    HasDerivAt (fun s : ℂ => poly_size_bound M τ e (z + s • v) / poly_size_bound M τ c₁ (z + s • v)) (coercion_difference M τ c₁ (z + s • v) v e) s := by
  unfold coercion_difference
  rw [compatible_complex_real_algebra_structure.scaled_eval_eq_normalized] at h0 ⊢
  exact compatible_complex_real_algebra_structure.theta_quotient_has_deriv_at_point h v h0 e
theorem unit_eigenvalue_nonzero (h0 : poly_size_bound M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), poly_size_bound M τ c₁ (z + s • v) ≠ 0 :=
  (differentiable_ultrametric_germ_davenport h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
theorem analyticAt_log_deriv_shifted {s : ℂ} (h0 : poly_size_bound M τ c₁ (z + s • v) ≠ 0) : AnalyticAt ℂ (cone_pullback_descent M τ c₁ z v) s :=
  ((differentiable_ultrametric_germ_davenport h c₁ z v).analyticAt s).deriv.div ((differentiable_ultrametric_germ_davenport h c₁ z v).analyticAt s) h0
theorem log_derivative_has_derivative_at_shift {s : ℂ} (h0 : poly_size_bound M τ c₁ (z + s • v) ≠ 0) : HasDerivAt (cone_pullback_descent M τ c₁ z v) (two_pow_d_le_D M τ c₁ (z + s • v) v) s := by
  refine (analyticAt_log_deriv_shifted h z v h0).differentiableAt.hasDerivAt.congr_deriv (Eq.symm ?_)
  have e : (logDeriv fun t : ℂ => poly_size_bound M τ c₁ (z + s • v + t • v)) = fun t => cone_pullback_descent M τ c₁ z v (s + t) := funext fun t => by
    simp only [add_assoc, ← add_smul]
    exact congrArg (· / _) (deriv_comp_const_add (fun s : ℂ => poly_size_bound M τ c₁ (z + s • v)) s t)
  rw [two_pow_d_le_D, e, deriv_comp_const_add, add_zero]
theorem difference_of_log_derivatives {s : ℂ} (h0 : poly_size_bound M τ c₁ (z + s • v) ≠ 0) {e : separating_model_data g M} (h1 : poly_size_bound M τ e (z + s • v) ≠ 0) :
    (poly_size_bound M τ e (z + s • v) / poly_size_bound M τ c₁ (z + s • v))⁻¹ * coercion_difference M τ c₁ (z + s • v) v e = cone_pullback_descent M τ e z v s - cone_pullback_descent M τ c₁ z v s := by
  rw [← (theta_quotient_has_deriv_at_point h z v h0 e).deriv, ← div_eq_inv_mul]
  exact logDeriv_div s h1 h0 (differentiable_ultrametric_germ_davenport h e z v s) (differentiable_ultrametric_germ_davenport h c₁ z v s)
theorem hasDerivAt_product_exp_quadratic {s : ℂ} (h0 : poly_size_bound M τ c₁ (z + s • v) ≠ 0) (a b c : ℂ) :
    HasDerivAt (fun s : ℂ => poly_size_bound M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c))
      (poly_size_bound M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c) * (cone_pullback_descent M τ c₁ z v s + 2 * Real.pi * I * (b + 2 * s * c))) s := by
  have a1 : HasDerivAt (fun s : ℂ => a + s * b + s ^ 2 * c) (b + 2 * s * c) s :=
    ((((hasDerivAt_id s).mul_const b).const_add a).add ((hasDerivAt_pow 2 s).mul_const c)).congr_deriv (by simp)
  refine ((differentiable_ultrametric_germ_davenport h c₁ z v s).hasDerivAt.mul (a1.const_mul (2 * Real.pi * I)).cexp).congr_deriv ?_
  rw [cone_pullback_descent, logDeriv_apply, ex]
  field_simp
end line

theorem hasDerivAt_finite_product_powers {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (e : ι → ℤ) (L : ι → ℂ) {s : ℂ} (h0 : ∀ i, f i s ≠ 0)
    (h : ∀ i, HasDerivAt (f i) (f i s * L i) s) :
    HasDerivAt (fun s => ∏ i ∈ t, f i s ^ e i) ((∏ i ∈ t, f i s ^ e i) * ∑ i ∈ t, e i * L i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (((hasDerivAt_zpow (e a) (f a s) (.inl (h0 a))).comp s (h a)).mul ih).congr_deriv ?_
    rw [zpow_sub_one₀ (h0 a), Function.comp_apply]
    have := h0 a
    field_simp

section tr
variable {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
abbrev degree_sequence (𝒰 : Ultrafilter ℕ) : (ℕ → ℂ) →+* Germ (𝒰 : Filter ℕ) ℂ := Germ.coeRingHom _
def structure_morphism_data (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) : Subring (ℂ → ℕ → ℂ) where
  carrier := {φ | ∃ d : ℕ → ℂ, δ (degree_sequence 𝒰 (φ 0)) = degree_sequence 𝒰 d ∧ ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0}
  mul_mem' := fun {φ ψ} ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * ψ 0 + φ 0 * d', by
    rw [Pi.mul_apply, map_mul, δ.leibniz, a, a', map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]; ring,
    (b.and b').mono fun _ h => h.1.mul h.2⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d + d', by rw [Pi.add_apply, map_add, map_add, a, a', map_add],
    (b.and b').mono fun _ h => h.1.add h.2⟩
  neg_mem' := fun ⟨d, a, b⟩ => ⟨-d, by rw [Pi.neg_apply, map_neg, map_neg, a, map_neg], b.mono fun _ h => h.neg⟩
  one_mem' := ⟨0, by rw [Pi.one_apply, map_one, δ.map_one_eq_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
  zero_mem' := ⟨0, by rw [Pi.zero_apply, map_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
variable {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)}
theorem constant_sequence_in_subring {a : ℕ → ℂ} (h : δ (degree_sequence 𝒰 a) = 0) : (fun _ => a) ∈ structure_morphism_data δ :=
  ⟨0, h.trans (map_zero _).symm, .of_forall fun _ => hasDerivAt_const _ _⟩
theorem mv_poly_eval_in_subring {ι : Type} {x : ι → ℂ → ℕ → ℂ} (h : ∀ i, x i ∈ structure_morphism_data δ) (P : MvPolynomial ι ℚ) :
    (fun s m => aeval (fun i => x i s m) P) ∈ structure_morphism_data δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact constant_sequence_in_subring ((congrArg δ ((degree_sequence 𝒰).map_rat_algebraMap a)).trans
      (δ.map_algebraMap ⟨algebraMap ℚ _ a, by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a⟩))
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem subring_membership_gives_germ_deriv {φ : ℂ → ℕ → ℂ} (h : φ ∈ structure_morphism_data δ) {d : ℕ → ℂ} (hd : ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0) :
    δ (degree_sequence 𝒰 (φ 0)) = degree_sequence 𝒰 d :=
  let ⟨_, a, b⟩ := h
  a.trans (Germ.coe_eq.2 ((b.and hd).mono fun _ h => h.1.unique h.2))
theorem germ_commutes_aeval {ι : Type} (x : ι → ℕ → ℂ) (P : MvPolynomial ι ℚ) :
    degree_sequence 𝒰 (fun m => aeval (fun i => x i m) P) = aeval (fun i => degree_sequence 𝒰 (x i)) P := by
  rw [← ring_hom_commutes_with_aeval_witt_vector_pair_constructions]
  exact congrArg _ (funext fun m => (ring_hom_commutes_with_aeval_witt_vector_pair_constructions (Pi.evalRingHom (fun _ => ℂ) m) x P).symm)
end tr

def combined_gauge_map {X : Type} (c₀ : optional_ordered_pair r → separating_model_data g M) (e : X → optional_ordered_pair r → ℤ) (T : triplet_structure (g + r)) : coefficient_sum_type g r M ⊕ X → ℂ :=
  Sum.elim (fun p => theta_series_lie_algebra.co M T p / theta_series_lie_algebra.co M T (p.1, c₀ p.1)) fun χ => ∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ e χ o
def eigenvector_equation (𝔲 : Sub r) (e : optional_ordered_pair r → ℤ) : Prop := ∑ o, e o = 0 ∧ ∀ S ∈ 𝔲, ∑ o, (e o : ℚ) * o.elim 0 (mod_p_map S) = 0
def auxiliary_system_transfer : Prop := ∀ g r M (𝔲 : Sub r) (D : cell_lifting_data g r M 𝔲) (E : vector_field_and_frame_conditions) V (c₀ : optional_ordered_pair r → separating_model_data g M),
  F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) V → ∃ (e : Fin D.n → optional_ordered_pair r → ℤ)
    (𝒢 : Set (MvPolynomial (coefficient_sum_type g r M ⊕ Fin D.n) E.toSubfield)), (∀ i, eigenvector_equation 𝔲 (e i)) ∧ ∀ T ∈ V,
    (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) → (∀ f ∈ 𝒢, aeval (combined_gauge_map c₀ e T) f = 0) ∧ ∀ (Δ : triplet_structure (g + r)) (S : triplet_structure r), Δ.IsSymm →
      delta_i Δ = 0 → S.IsSymm → local_section_membership_in_twisted 𝔲 V T → (∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (combined_gauge_map c₀ e (perturbed_matrix T Δ S s)) f = 0) →
      ∀ (X : Type) (e' : X → optional_ordered_pair r → ℤ), (∀ χ, eigenvector_equation 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map c₀ e' (perturbed_matrix T Δ S s) j = combined_gauge_map c₀ e' T j
def bijective_exponent_construction : Prop := ∀ r (𝔲 : Sub r) (s : Finset (algebraic_structure_data_centralizer_adjoin_approximation r)), Function.Bijective (fun (S : 𝔲) (m : s) => mod_p_map S.1 m.1) →
  ∃ e : algebraic_structure_data_centralizer_adjoin_approximation r → optional_ordered_pair r → ℤ, ∀ μ, eigenvector_equation 𝔲 (e μ) ∧ (μ ∉ s → e μ (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e μ (some μ') = 0

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
