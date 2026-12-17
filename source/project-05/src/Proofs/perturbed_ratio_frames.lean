module
public import Proofs.schanuel_generated_subalgebra
public import Proofs.derivation_evaluation_formula
public import Proofs.derivation_det_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def perturbed_ratio (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (tree_eval θ lam y) :=
  lift_to_away_den S θ lam y j l / lift_to_away_den S θ lam y j b + ((ε : ℕ) : gen (tree_eval θ lam y))

theorem sum_in_generated_ring (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (tree_eval θ lam y) :=
  sum_mem fun a _ => mul_mem (lam_in_set_C S θ lam y _)
    (jacobian_criterion_and_field_adjoin_construction.aeval_in_valuation_subring_mv_poly_coefficient_bounds (gen (tree_eval θ lam y)).toSubalgebra (k_in_generated_set S θ lam y hθ)
      (fun m => (div_mem (y_in_generated_set S θ lam y _) (y_in_generated_set S θ lam y _) : _ ∈ gen (tree_eval θ lam y))) _)

def generated_ring_element_from_sum (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (tree_eval θ lam y) :=
  ⟨_, sum_in_generated_ring S θ lam y hθ j b i l⟩

def theta_as_generated_ring_element (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (tree_eval θ lam y) :=
  ⟨algebraMap S.k C θ, k_in_generated_set S θ lam y hθ θ⟩

def lambda_element_in_generated_ring (ia : Fin p × Fin S.ω.g) : gen (tree_eval θ lam y) :=
  ⟨algebraMap S.E C (lam ia), lam_in_set_C S θ lam y ia⟩

open Classical in
def ratio_map : Finset (gen (tree_eval θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => perturbed_ratio S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def determinant_via_basis {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (tree_eval θ lam y)) (Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y))))
    (u : Fin d → gen (tree_eval θ lam y)) : gen (tree_eval θ lam y) :=
  (pair_instance_from_basis (tree_eval θ lam y) shift_deriv).determinant_ratio u

open Classical in
def frames {d : ℕ} (shift_deriv : Basis (Fin d) (gen (tree_eval θ lam y)) (Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y)))) :
    Finset (Fin d → gen (tree_eval θ lam y)) :=
  (Fintype.piFinset fun _ => ratio_map S θ lam y).filter fun β => (pair_instance_from_basis (tree_eval θ lam y) shift_deriv).determinant_ratio β ≠ 0

open Classical in
def denominators_finset (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (tree_eval θ lam y)) (Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y)))) :
    Finset (gen (tree_eval θ lam y)) :=
  ratio_map S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      generated_ring_element_from_sum S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (tree_eval θ lam y)))⁻¹) ∪ {theta_as_generated_ring_element S θ lam y hθ} ∪
    (Finset.univ.image (lambda_element_in_generated_ring S θ lam y)) ∪
    (frames S θ lam y shift_deriv).image (pair_instance_from_basis (tree_eval θ lam y) shift_deriv).determinant_ratio

def evaluation_map_option {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : pointed_stalk_hom (gen (tree_eval θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (theta_as_generated_ring_element S θ lam y hθ)) fun ia => z.val (lambda_element_in_generated_ring S θ lam y ia)

def product_of_max_norms {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem main_expansion_formula (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (tree_eval θ lam y)) (Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, perturbed_ratio S θ lam y j b l (ε l) ≠ 0) :
    cross_product_symmetry S θ lam y hθ n o j₀ shift_deriv J = ((n j : gen (tree_eval θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, generated_ring_element_from_sum S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else perturbed_ratio S θ lam y j b (τ i) (ε (τ i)))) *
        determinant_via_basis S θ lam y shift_deriv fun i => perturbed_ratio S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y)) → gen (tree_eval θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (lift_to_away_den S θ lam y j₀ l)
  have quadratic_form_real_part_nonnegativity : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have linear_map_diff : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y))),
      (∀ t : gen (tree_eval θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.gen_element_of_index_schanuel_main_existence a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ quadratic_form_real_part_nonnegativity]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, auxiliary_element, lift_to_away_den, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (tree_eval θ lam y) := fun l =>
    div_mem (y_in_generated_set S θ lam y _) (y_in_generated_set S θ lam y _)
  have existence_special_eigenvector : ∀ l, (⟨_, hx l⟩ : gen (tree_eval θ lam y)) = lift_to_away_den S θ lam y j l / lift_to_away_den S θ lam y j b := fun l =>
    Subtype.ext (by simp [lift_to_away_den])
  let ℓ : Fin (S.r + 1) → gen (tree_eval θ lam y) := fun l => perturbed_ratio S θ lam y j b l (ε l)
  let fin_map : Fin p → Fin (S.r + 1) → gen (tree_eval θ lam y) := fun i l =>
    generated_ring_element_from_sum S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (tree_eval θ lam y))⁻¹ * ∑ l, generated_ring_element_from_sum S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [number_theoretic_property_implies_schwarz_lemma.derivation_evaluation_formula_finite_place_valuation_subrings_and_evaluation_bounds S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (tree_eval θ lam y)) hE h linear_map_diff j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have log_height_bound : ∀ i (D : Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y))) l,
      fin_map i l * (D (ℓ l) / ℓ l) = generated_ring_element_from_sum S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, perturbed_ratio, hε0 l hl, existence_special_eigenvector]
      simp only [fin_map, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, perturbed_ratio, existence_special_eigenvector]
      simp only [fin_map, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (tree_eval θ lam y))⁻¹ * ∑ l, fin_map i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (log_height_bound i D l).symm)
  exact number_theoretic_property_implies_schwarz_lemma.derivation_determinant_factorization shift_deriv h _ fin_map ℓ hh J

end valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
