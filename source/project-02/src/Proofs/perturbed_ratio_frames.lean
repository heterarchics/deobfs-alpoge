module
public import Proofs.schanuel_generated_subalgebra
public import Proofs.derivation_evaluation_formula
public import Proofs.derivation_det_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def var_inr (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (combined_field_map θ lam y) :=
  evaluation_2 S θ lam y j l / evaluation_2 S θ lam y j b + ((ε : ℕ) : gen (combined_field_map θ lam y))

theorem sum_in_generated_ring (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (combined_field_map θ lam y) :=
  sum_mem fun a _ => mul_mem (lam_in_set_C S θ lam y _)
    (jacobian_criterion_and_field_adjoin_construction.aeval_fin_bot_in_adjoin (gen (combined_field_map θ lam y)).toSubalgebra (constant_function_in_set S θ lam y hθ)
      (fun m => (div_mem (values_in_subring S θ lam y _) (values_in_subring S θ lam y _) : _ ∈ gen (combined_field_map θ lam y))) _)

def generated_ring_element_from_sum (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (combined_field_map θ lam y) :=
  ⟨_, sum_in_generated_ring S θ lam y hθ j b i l⟩

def theta_as_generated_ring_element (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (combined_field_map θ lam y) :=
  ⟨algebraMap S.k C θ, constant_function_in_set S θ lam y hθ θ⟩

def lambda_element_in_generated_ring (ia : Fin p × Fin S.ω.g) : gen (combined_field_map θ lam y) :=
  ⟨algebraMap S.E C (lam ia), lam_in_set_C S θ lam y ia⟩

open Classical in
def ratio_map : Finset (gen (combined_field_map θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => var_inr S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def determinant_via_basis {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (u : Fin d → gen (combined_field_map θ lam y)) : gen (combined_field_map θ lam y) :=
  (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).determinant_ratio u

open Classical in
def frames {d : ℕ} (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y)))) :
    Finset (Fin d → gen (combined_field_map θ lam y)) :=
  (Fintype.piFinset fun _ => ratio_map S θ lam y).filter fun β => (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).determinant_ratio β ≠ 0

open Classical in
def specialization_set (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y)))) :
    Finset (gen (combined_field_map θ lam y)) :=
  ratio_map S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      generated_ring_element_from_sum S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (combined_field_map θ lam y)))⁻¹) ∪ {theta_as_generated_ring_element S θ lam y hθ} ∪
    (Finset.univ.image (lambda_element_in_generated_ring S θ lam y)) ∪
    (frames S θ lam y shift_deriv).image (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).determinant_ratio

def evaluation_map_option {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (theta_as_generated_ring_element S θ lam y hθ)) fun ia => z.val (lambda_element_in_generated_ring S θ lam y ia)

def product_of_max_norms {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem main_expansion_formula (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, var_inr S θ lam y j b l (ε l) ≠ 0) :
    reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J = ((n j : gen (combined_field_map θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, generated_ring_element_from_sum S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else var_inr S θ lam y j b (τ i) (ε (τ i)))) *
        determinant_via_basis S θ lam y shift_deriv fun i => var_inr S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y)) → gen (combined_field_map θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (evaluation_2 S θ lam y j₀ l)
  have quadratic_form_real_part_nonnegativity : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have linear_map_diff : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))),
      (∀ t : gen (combined_field_map θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.gen_element_of_index_schanuel_main_existence a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ quadratic_form_real_part_nonnegativity]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, auxiliary_element, evaluation_2, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (combined_field_map θ lam y) := fun l =>
    div_mem (values_in_subring S θ lam y _) (values_in_subring S θ lam y _)
  have existence_special_eigenvector : ∀ l, (⟨_, hx l⟩ : gen (combined_field_map θ lam y)) = evaluation_2 S θ lam y j l / evaluation_2 S θ lam y j b := fun l =>
    Subtype.ext (by simp [evaluation_2])
  let ℓ : Fin (S.r + 1) → gen (combined_field_map θ lam y) := fun l => var_inr S θ lam y j b l (ε l)
  let fin_map : Fin p → Fin (S.r + 1) → gen (combined_field_map θ lam y) := fun i l =>
    generated_ring_element_from_sum S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (combined_field_map θ lam y))⁻¹ * ∑ l, generated_ring_element_from_sum S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [number_theoretic_property_implies_schwarz_lemma.field_element_ratio_identity_number_field_approximation_and_witt_vectors S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (combined_field_map θ lam y)) hE h linear_map_diff j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have log_height_bound : ∀ i (D : Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))) l,
      fin_map i l * (D (ℓ l) / ℓ l) = generated_ring_element_from_sum S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, var_inr, hε0 l hl, existence_special_eigenvector]
      simp only [fin_map, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, var_inr, existence_special_eigenvector]
      simp only [fin_map, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (combined_field_map θ lam y))⁻¹ * ∑ l, fin_map i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (log_height_bound i D l).symm)
  exact number_theoretic_property_implies_schwarz_lemma.derivation_determinant_factorization shift_deriv h _ fin_map ℓ hh J

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
