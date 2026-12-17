import Proofs.lattice_matrix_transfer
import Proofs.tau_matrix_decomposition
import Proofs.symplectic_mobius_action
import Proofs.matrix_tor_preserves
import Proofs.diophantine_approximation_bound
import Proofs.matrix_submodule_closure

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.integer_to_real_matrix_mapping
open Matrix
open matrix_quadratic_form_bounds (valuation_ring_structure real_matrix fin_g_coproduct symm_implies cast_to_complex)
open approximation_growth_bounds (growth_param_conditions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem matrix_to_real_identity {κ : Type} [DecidableEq κ] : integer_matrix_cocycle ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem int_matrix_to_real_zero {α β : Type} : integer_matrix_cocycle ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem int_matrix_to_real_fromBlocks {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : integer_matrix_cocycle ℝ (fromBlocks A B C D) = fromBlocks (integer_matrix_cocycle ℝ A) (integer_matrix_cocycle ℝ B) (integer_matrix_cocycle ℝ C) (integer_matrix_cocycle ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem int_matrix_to_real_block_subtraction {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem block_matrix_trace {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem lattice_equiv_commutes_with_real_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (L : graded_system Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ integer_matrix_cocycle ℝ x * L.j = L.j * integer_matrix_cocycle ℝ x := by
  show (integer_matrix_cocycle ℝ x * L.j = L.j * integer_matrix_cocycle ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), integer_matrix_cocycle modular_family_torsion x * L.ρ s = L.ρ s * integer_matrix_cocycle modular_family_torsion x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem proj_iff_comm_trace_condition {ι : Type} [Fintype ι] [DecidableEq ι] (L : graded_system Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    integer_matrix_cocycle ℝ y * L.j = L.j * integer_matrix_cocycle ℝ y ∧ ∀ z, integer_matrix_cocycle ℝ z * L.j = L.j * integer_matrix_cocycle ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, lattice_equiv_commutes_with_real_matrix]

theorem neg_commute_implies_commute {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem commute_implies_neg_commute {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem proj_condition_transfer_via_splitting {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : integer_matrix_cocycle ℝ a * j = M * integer_matrix_cocycle ℝ a) (hb : integer_matrix_cocycle ℝ b * M = j * integer_matrix_cocycle ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, integer_matrix_cocycle ℝ y * M = M * integer_matrix_cocycle ℝ y ∧
      ∀ z, integer_matrix_cocycle ℝ z * M = M * integer_matrix_cocycle ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, integer_matrix_cocycle ℝ y * j = j * integer_matrix_cocycle ℝ y ∧
      ∀ z, integer_matrix_cocycle ℝ z * j = j * integer_matrix_cocycle ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [int_matrix_cast_mul]
    calc integer_matrix_cocycle ℝ b * integer_matrix_cocycle ℝ y * integer_matrix_cocycle ℝ a * j = integer_matrix_cocycle ℝ b * (integer_matrix_cocycle ℝ y * M) * integer_matrix_cocycle ℝ a := by
          rw [Matrix.mul_assoc _ (integer_matrix_cocycle ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = integer_matrix_cocycle ℝ b * M * integer_matrix_cocycle ℝ y * integer_matrix_cocycle ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (integer_matrix_cocycle ℝ b * integer_matrix_cocycle ℝ y * integer_matrix_cocycle ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : integer_matrix_cocycle ℝ (a * z * b) * M = M * integer_matrix_cocycle ℝ (a * z * b) := by
      simp only [int_matrix_cast_mul]
      calc integer_matrix_cocycle ℝ a * integer_matrix_cocycle ℝ z * integer_matrix_cocycle ℝ b * M = integer_matrix_cocycle ℝ a * (integer_matrix_cocycle ℝ z * j) * integer_matrix_cocycle ℝ b := by
            rw [Matrix.mul_assoc _ (integer_matrix_cocycle ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = integer_matrix_cocycle ℝ a * j * integer_matrix_cocycle ℝ z * integer_matrix_cocycle ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (integer_matrix_cocycle ℝ a * integer_matrix_cocycle ℝ z * integer_matrix_cocycle ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem proj_condition_block_diagonal {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, integer_matrix_cocycle ℝ y * M = M * integer_matrix_cocycle ℝ y ∧
      ∀ z, integer_matrix_cocycle ℝ z * M = M * integer_matrix_cocycle ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, integer_matrix_cocycle ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * integer_matrix_cocycle ℝ y ∧
      ∀ z, integer_matrix_cocycle ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * integer_matrix_cocycle ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f C0prime_lower_bound) (f n0_cubed_le_n) (f delta_le_v0_times_2T), ?_, fun z hz => ?_⟩
  · simp only [int_matrix_to_real_fromBlocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [int_matrix_to_real_fromBlocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, int_matrix_to_real_block_subtraction, fromBlocks_multiply, block_matrix_trace, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem centralizer_of_bottom_iff_commute {h : ℕ} (S : Set (real_matrix h ℚ)) (x : real_matrix h ℚ) :
    x ∈ bilinear_form_shift_operator.commutator_set S ((⊥ : Submodule ℚ (real_matrix h ℚ)) : Set (real_matrix h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [bilinear_form_shift_operator.commutator_set, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def centralizer_submodule_integer_to_real_matrix_mapping {h : ℕ} (S : Set (real_matrix h ℚ)) : Submodule ℚ (real_matrix h ℚ) where
  carrier := bilinear_form_shift_operator.commutator_set S ((⊥ : Submodule ℚ (real_matrix h ℚ)) : Set (real_matrix h ℚ))
  add_mem' {x x'} hx hx' := (centralizer_of_bottom_iff_commute S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (centralizer_of_bottom_iff_commute S x).1 hx y hy, (centralizer_of_bottom_iff_commute S x').1 hx' y hy]
  zero_mem' := (centralizer_of_bottom_iff_commute S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (centralizer_of_bottom_iff_commute S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (centralizer_of_bottom_iff_commute S x).1 hx y hy]

theorem carrier_monotone {h : ℕ} {a b : matrix_quadratic_form_bounds.Lie h} (hle : a ≤ b) : matrix_quadratic_form_bounds.real_span_lie a ≤ matrix_quadratic_form_bounds.real_span_lie b := by
  unfold matrix_quadratic_form_bounds.real_span_lie matrix_quadratic_form_bounds.real_span_of_rational_set
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem centralizer_membership_iff_toR_commute {h : ℕ} {τ : valuation_ring_structure h} (hτ : τ ∈ symm_implies h) (x : real_matrix h ℚ) :
    x ∈ centralizer_submodule_integer_to_real_matrix_mapping (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (real_matrix h ℚ)) ↔ matrix_quadratic_form_bounds.toR x * cast_to_complex τ = cast_to_complex τ * matrix_quadratic_form_bounds.toR x := by
  obtain ⟨-, -, -, center_eq_comap_3, hmt⟩ := matrix_quadratic_form_bounds.gl_secondary_theorem h
  obtain ⟨𝔷, h_z_exists_2, h_zeta_prop_4⟩ := center_eq_comap_3 {x}
  obtain ⟨hadm, exists_orthogonal_nilpotent_element⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (centralizer_of_bottom_iff_commute _ x).2 fun y hy => ?_⟩
  · have hle : matrix_quadratic_form_bounds.minimal_sub_object τ ≤ 𝔷 := fun y hy => (h_z_exists_2 y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((centralizer_of_bottom_iff_commute _ x).1 hx y hy).symm
    exact ((h_zeta_prop_4 (cast_to_complex τ)).1 (carrier_monotone hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_lie 𝔷 := (h_zeta_prop_4 (cast_to_complex τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((h_z_exists_2 y).1 (exists_orthogonal_nilpotent_element 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem monotone_in_Y_bound {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : bilinear_form_shift_operator.choice_admissibility U A) (hAB : A ≤ B) : bilinear_form_shift_operator.choice_admissibility U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem toR_of_eq_coe_integer_to_real_matrix_mapping_2 {h : ℕ} (z : real_matrix h ℤ) : matrix_quadratic_form_bounds.toR (bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator z) = integer_matrix_cocycle ℝ z := by
  ext i k; simp [matrix_quadratic_form_bounds.toR, bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator]

theorem toR_map_int_cast {h : ℕ} (z : real_matrix h ℤ) : matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.int_to_rat_matrix z) = integer_matrix_cocycle ℝ z := by
  ext i k; simp [matrix_quadratic_form_bounds.toR, matrix_quadratic_form_bounds.int_to_rat_matrix]

theorem smul_sub_distributive {h : ℕ} (N : ℕ) (x B : real_matrix h ℤ) :
    bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator (N • x - B) = (N : ℚ) • bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator x - bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator B := by
  ext i k
  simp only [bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem neg_J_map_cast_eq_neg_J_real {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem holds_for_neg_tau_J {h : ℕ} {τ : valuation_ring_structure h} (hτ : τ ∈ symm_implies h) :
    complex_torus_lattice.structure_involution_properties (fun _ => (1 : modular_family_torsion)) (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, homogeneous_submodule_as_span, hpos, -⟩ := (matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -cast_to_complex τ * -cast_to_complex τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-cast_to_complex τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (cast_to_complex τ)ᵀ * Matrix.J (Fin h) ℝ = matrix_quadratic_form_bounds.neg_j_times_tau τ := by
      rw [matrix_quadratic_form_bounds.neg_j_times_tau]; exact eq_neg_of_add_eq_zero_left homogeneous_submodule_as_span
    rw [neg_J_map_cast_eq_neg_J_real, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [graded_system.orthogonal_rep_trivial]

theorem of_centralizer_submodule {h : ℕ} {τ : valuation_ring_structure h} (adj : list_extension_degree_bound) (hτ : τ ∈ symm_implies h) :
    bilinear_form_shift_operator.nondegenerate_set (centralizer_submodule_integer_to_real_matrix_mapping (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (real_matrix h ℚ)) : Set (real_matrix h ℚ)) := by
  intro x hx h_trace_zero
  obtain ⟨m, B, hm, hB⟩ := bilinear_form_shift_operator.Z.loc_scale x
  have adj_orthogonal := (adj Unit (fin_g_coproduct h) (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (holds_for_neg_tau_J hτ)).2
  have hxc := (centralizer_membership_iff_toR_commute hτ x).1 hx
  have h_indexed_eq : integer_matrix_cocycle ℝ B = (m : ℝ) • matrix_quadratic_form_bounds.toR x := by
    rw [← toR_of_eq_coe_integer_to_real_matrix_mapping_2, hB]; ext i k; simp [matrix_quadratic_form_bounds.toR]
  have b_le_approximation : B ∈ Hom (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) ⊥ := by
    rw [lattice_equiv_commutes_with_real_matrix]
    show integer_matrix_cocycle ℝ B * -cast_to_complex τ = -cast_to_complex τ * integer_matrix_cocycle ℝ B
    rw [h_indexed_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have h_fiber_eq : ∀ z ∈ Hom (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [lattice_equiv_commutes_with_real_matrix] at hz
    have hz' : bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator z ∈ centralizer_submodule_integer_to_real_matrix_mapping (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (real_matrix h ℚ)) :=
      (centralizer_membership_iff_toR_commute hτ _).2 (by rw [toR_of_eq_coe_integer_to_real_matrix_mapping_2]; exact neg_commute_implies_commute hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← bilinear_form_shift_operator.Z.trace_int_cast_mul_commutes, hB, Matrix.smul_mul, Matrix.trace_smul, h_trace_zero _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := adj_orthogonal B b_le_approximation h_fiber_eq
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem conjugation_preserves_matrix_property_integer_to_real_matrix_mapping {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : valuation_ring_structure h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ symm_implies h) (hf : circuit_element j τ) (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative h) : circuit_element j (matrix_quadratic_form_bounds.H_det_one γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, homogeneous_submodule_as_span, -, hα⟩ := matrix_quadratic_form_bounds.helper_lemma h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : integer_matrix_cocycle ℝ (γ⁻¹).1 * integer_matrix_cocycle ℝ γ.1 = 1 := by rw [← int_matrix_cast_mul, h1, matrix_to_real_identity]
  have inv_mul_cancel_6 : ∀ {μ : Type} (Y : Matrix (fin_g_coproduct h) μ ℝ), integer_matrix_cocycle ℝ (γ⁻¹).1 * (integer_matrix_cocycle ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : cast_to_complex (matrix_quadratic_form_bounds.H_det_one γ.1 τ) = integer_matrix_cocycle ℝ γ.1 * cast_to_complex τ * integer_matrix_cocycle ℝ (γ⁻¹).1 := by
    have := ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, toR_map_int_cast, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, inv_mul_cancel_6]
  · calc integer_matrix_cocycle ℝ (b * (γ⁻¹).1) * -cast_to_complex (matrix_quadratic_form_bounds.H_det_one γ.1 τ) = -(integer_matrix_cocycle ℝ b * (cast_to_complex τ * integer_matrix_cocycle ℝ (γ⁻¹).1)) := by
          rw [int_matrix_cast_mul, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, inv_mul_cancel_6]
      _ = integer_matrix_cocycle ℝ b * -cast_to_complex τ * integer_matrix_cocycle ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * integer_matrix_cocycle ℝ (b * (γ⁻¹).1) := by rw [hb, int_matrix_cast_mul, Matrix.mul_assoc]

theorem index_type_constructor {h R X : ℕ} {τ : valuation_ring_structure h} (adj : list_extension_degree_bound) (num : ackermann_growth_bounds_3) (hR : growth_param_conditions R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ symm_implies h) (hc : complex_torus_lattice.Core τ X) : ∃ N ≤ power_sum_product_bound 4 R X, (0 < N ∧ ∀ x : Matrix (fin_g_coproduct h) (fin_g_coproduct h) ℤ, ∃ y,
      integer_matrix_cocycle ℝ y * -cast_to_complex τ = -cast_to_complex τ * integer_matrix_cocycle ℝ y ∧
        ∀ z, integer_matrix_cocycle ℝ z * -cast_to_complex τ = -cast_to_complex τ * integer_matrix_cocycle ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (fin_g_coproduct h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := centralizer_membership_iff_toR_commute hτ
  have eval_homogeneous_scaling_integral_nullstellensatz : bilinear_form_shift_operator.choice_admissibility (centralizer_submodule_integer_to_real_matrix_mapping (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (real_matrix h ℚ)) : Set (real_matrix h ℚ)) (power_sum_product_bound 2 R X : ℝ) := by
    obtain ⟨c2, norm_inv_two_complex_le_one, H2⟩ := bilinear_form_shift_operator.Z.submodule_operations_diophantine_bound_matrix_diophantine_approximation bilinear_form_shift_operator.valuation_map_eq_val (fin_g_coproduct h) R hR hcard
    have hbot : bilinear_form_shift_operator.choice_admissibility ((⊥ : Submodule ℚ (real_matrix h ℚ)) : Set (real_matrix h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (matrix_quadratic_form_bounds.minimal_sub_object τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine monotone_in_Y_bound h2 ?_
    have : (X + 2) ^ c2 ≤ power_sum_product_bound 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ approximation_growth_bounds.E 2 R
      exact Nat.pow_le_pow_right (by omega) norm_inv_two_complex_le_one
    exact_mod_cast this
  have hnd := of_centralizer_submodule adj hτ
  obtain ⟨c1, hc1, H1⟩ := bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (fin_g_coproduct h) R hR hcard
  obtain ⟨N, hD, h_factorial_bound⟩ :=
    (H1 (centralizer_submodule_integer_to_real_matrix_mapping (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (real_matrix h ℚ))) (power_sum_product_bound 2 R X : ℝ) (Nat.cast_nonneg _) eval_homogeneous_scaling_integral_nullstellensatz).2 hnd
  have hN : N ≤ power_sum_product_bound 4 R X := by
    have h0 : (power_sum_product_bound 2 R X + 2) ^ c1 ≤ power_sum_product_bound 1 R (power_sum_product_bound 2 R X) := by
      show (power_sum_product_bound 2 R X + 2) ^ c1 ≤ (power_sum_product_bound 2 R X + 2) ^ approximation_growth_bounds.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (power_sum_product_bound 1 R (power_sum_product_bound 2 R X) : ℝ) := h_factorial_bound.trans (by exact_mod_cast h0)
    have h_coeff_eq_13 : N ≤ power_sum_product_bound 1 R (power_sum_product_bound 2 R X) := by exact_mod_cast h1
    exact h_coeff_eq_13.trans (num.1 1 2 4 R (power_sum_product_bound 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, h_sl3_instance⟩ := hD.2 x
  refine ⟨B, commute_implies_neg_commute (by rw [← toR_of_eq_coe_integer_to_real_matrix_mapping_2]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator z ∈ centralizer_submodule_integer_to_real_matrix_mapping (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (real_matrix h ℚ)) :=
    (key _).2 (by rw [toR_of_eq_coe_integer_to_real_matrix_mapping_2]; exact neg_commute_implies_commute hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← bilinear_form_shift_operator.Z.trace_int_cast_mul_commutes, smul_sub_distributive]; exact h_sl3_instance _ hz'
  exact_mod_cast this

end complex_torus_lattice.P.integer_to_real_matrix_mapping

open Matrix complex_torus_lattice complex_torus_lattice.P.integer_to_real_matrix_mapping
open matrix_quadratic_form_bounds (cast_to_complex)

theorem complex_torus_lattice.P.proj_comp_distrib (adj : complex_torus_lattice.list_extension_degree_bound) (num : complex_torus_lattice.ackermann_growth_bounds_3) : complex_torus_lattice.invariant_diagonal_intersection := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => conjugation_preserves_matrix_property_integer_to_real_matrix_mapping hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := index_type_constructor adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(integer_matrix_cocycle ℝ b * cast_to_complex τ) = j * integer_matrix_cocycle ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (proj_iff_comm_trace_condition _ N).2 (proj_condition_transfer_via_splitting a b hba ha hb hP), (proj_iff_comm_trace_condition _ N).2 ?_⟩
  exact proj_condition_transfer_via_splitting (j := fromBlocks j 0 0 (-cast_to_complex τ)) (M := fromBlocks (-cast_to_complex τ) 0 0 (-cast_to_complex τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [int_matrix_to_real_fromBlocks]; simp [fromBlocks_multiply, ha])
    (by rw [int_matrix_to_real_fromBlocks]; simp [fromBlocks_multiply, hb]) (proj_condition_block_diagonal hP)
