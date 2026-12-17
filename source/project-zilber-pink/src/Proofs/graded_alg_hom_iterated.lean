import Proofs.fiberwise_submodule_rank_transfer
import Proofs.block_matrix_posdef

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.B
open Matrix Module Complex theta_series_lie_algebra theta_series_lie_algebra.axiom_dimension_formula theta_series_lie_algebra.LT.block_matrix_bilinear
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct anti_commutes_with_J Lie cast_to_complex)
open theta_series_lie_algebra.lie_ideal_dimension_bounds (reindex_family_via_equiv_structure_transfer_via_reindexing block_matrix_symm_posdef)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def double_poly_map (g₁ r₁ g r : ℕ) : (matrix_over (g₁ + r₁) R × matrix_over (g + r) R) →ₐ[R] matrix_over ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => map_finset_sum_matrix p.1 p.2, fun _ _ => (add_add_lie_algebra_decomposition ..).symm⟩, fun _ _ => (smul_lie_algebra_decomposition ..).symm⟩ block_diag_one_lie_algebra_decomposition fun _ _ => (blockDiag_mul_block_matrix_bilinear ..).symm
theorem zero_ring_subsingleton (A B : matrix_over 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def diag_self (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] matrix_over 0 R := AlgHom.ofLinearMap 0 (zero_ring_subsingleton R _ _) fun _ _ => zero_ring_subsingleton R _ _
def approx_star {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def graded_alg_hom_iterated : (j : ℕ) → (Fin j → matrix_over (g + r) R) →ₐ[R] matrix_over (g * j + r * j) R
  | 0 => diag_self R _
  | j + 1 => (double_poly_map R (g * j) (r * j) g r).comp (approx_star R (graded_alg_hom_iterated j))
def polynomial_nat_bounded_by_power : (j : ℕ) → (Fin j → matrix_over g R) →ₐ[R] matrix_over (g * j) R
  | 0 => diag_self R _
  | j + 1 => (double_poly_map R (g * j) 0 g 0).comp (approx_star R (polynomial_nat_bounded_by_power j))
variable {R}
theorem fin_succ_eq_of_init_and_last {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem graded_alg_hom_injective : ∀ j, Function.Injective (graded_alg_hom_iterated (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := block_diag_injective_lie_algebra_decomposition (g₁ := g * j) (r₁ := r * j) h; fin_succ_eq_of_init_and_last (graded_alg_hom_injective j this.1) this.2
theorem pure_graded_alg_hom_injective : ∀ j, Function.Injective (polynomial_nat_bounded_by_power (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := block_diag_injective_lie_algebra_decomposition (g₁ := g * j) (r₁ := 0) (r := 0) h; fin_succ_eq_of_init_and_last (pure_graded_alg_hom_injective j this.1) this.2
theorem graded_component_preservation : ∀ j (A : Fin j → matrix_over (g + r) R), anti_commutes_with_J (graded_alg_hom_iterated R j A) → ∀ i, anti_commutes_with_J (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (block_diag_pred_iff (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨graded_component_preservation j (Fin.init A) this.1, this.2⟩
theorem pure_graded_property_lift : ∀ j (A : Fin j → matrix_over g R), (∀ i, anti_commutes_with_J (A i)) → anti_commutes_with_J (polynomial_nat_bounded_by_power R j A)
  | 0, _, _ => zero_ring_subsingleton R _ _
  | j + 1, A, h => (block_diag_pred_iff (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨pure_graded_property_lift j (Fin.init A) fun _ => h _, h _⟩
theorem scalar_action_component_wise (c : R) : ∀ j (A : Fin j → matrix_over (g + r) R), (∀ k, graded_alg_hom_iterated R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (block_diag_low_eigenvalue_split (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨scalar_action_component_wise c j (Fin.init A) this.1, this.2⟩
theorem block_diag_det_bool (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) : submatrix_top_left_sum_type (map_finset_sum_matrix A B) = map_finset_sum_matrix (r₁ := 0) (r := 0) (submatrix_top_left_sum_type A) (submatrix_top_left_sum_type B) :=
  eigenvector_separation (r₁ := 0) (r := 0) fun u v => by
    have fintype_index : ∀ u : fin_g_coproduct g₁ ⊕ fin_g_coproduct g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ 0 g 0 u) =
        sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((sumSumComm_inl_inl _).trans (congrArg Sum.inl (sum_inl_castAdd_eq_castAdd_castAdd (r₁ := 0) a)))).trans ((sumSumComm_inl_inl _).trans (congrArg Sum.inl (sum_inl_castAdd_eq_castAdd_castAdd a))).symm,
        (congrArg _ ((sumSumComm_inl_inr _).trans (congrArg Sum.inr (sum_inl_castAdd_eq_castAdd_castAdd (r₁ := 0) a)))).trans ((sumSumComm_inl_inr _).trans (congrArg Sum.inr (sum_inl_castAdd_eq_castAdd_castAdd a))).symm,
        (congrArg _ ((sumSumComm_inr_inl _).trans (congrArg Sum.inl (sum_inr_castAdd_eq_castAdd_natAdd (r := 0) a)))).trans ((sumSumComm_inr_inl _).trans (congrArg Sum.inl (sum_inr_castAdd_eq_castAdd_natAdd a))).symm,
        (congrArg _ ((sumSumComm_inr_inr _).trans (congrArg Sum.inr (sum_inr_castAdd_eq_castAdd_natAdd (r := 0) a)))).trans ((sumSumComm_inr_inr _).trans (congrArg Sum.inr (sum_inr_castAdd_eq_castAdd_natAdd a))).symm]
    refine ((congrArg₂ (map_finset_sum_matrix A B) (fintype_index u) (fintype_index v)).trans ((blockDiag_apply_eq_fromBlocks ..).trans ?_)).trans (blockDiag_apply_eq_fromBlocks ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem block_diag_map_commutes_linear_algebra_transfer : ∀ j (A : Fin j → matrix_over (g + r) R), submatrix_top_left_sum_type (graded_alg_hom_iterated R j A) = polynomial_nat_bounded_by_power R j fun i => submatrix_top_left_sum_type (A i)
  | 0, _ => zero_ring_subsingleton R _ _
  | j + 1, A => (block_diag_det_bool (graded_alg_hom_iterated R j (Fin.init A)) _).trans (congrArg (map_finset_sum_matrix (r₁ := 0) (r := 0) · _) (block_diag_map_commutes_linear_algebra_transfer j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem block_diag_map_ring_hom_linear_algebra_transfer : ∀ j (A : Fin j → matrix_over (g + r) R), (graded_alg_hom_iterated R j A).map f = graded_alg_hom_iterated S j fun i => (A i).map f
  | 0, _ => zero_ring_subsingleton S _ _
  | j + 1, A => (blockDiag_map_block_matrix_bilinear f h (graded_alg_hom_iterated R j (Fin.init A)) _).trans (congrArg (map_finset_sum_matrix · _) (block_diag_map_ring_hom_linear_algebra_transfer j _))
theorem vec_block_diag_map_ring_hom : ∀ j (A : Fin j → matrix_over g R), (polynomial_nat_bounded_by_power R j A).map f = polynomial_nat_bounded_by_power S j fun i => (A i).map f
  | 0, _ => zero_ring_subsingleton S _ _
  | j + 1, A => (blockDiag_map_block_matrix_bilinear (r₁ := 0) (r := 0) f h (polynomial_nat_bounded_by_power R j (Fin.init A)) _).trans (congrArg (map_finset_sum_matrix (r₁ := 0) (r := 0) · _) (vec_block_diag_map_ring_hom j _))
end
theorem block_diag_complex_coe (A : Fin j → matrix_over (g + r) ℚ) : toC (graded_alg_hom_iterated ℚ j A) = graded_alg_hom_iterated ℂ j fun i => toC (A i) := block_diag_map_ring_hom_linear_algebra_transfer Rat.cast_zero j A
theorem block_diag_injective_linear_algebra_transfer : ∀ j, Function.Injective (reindex_family_via_equiv_structure_transfer_via_reindexing (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (box_add_rearrangement (g * j) (r * j) g r) _).injective h)
    fin_succ_eq_of_init_and_last (block_diag_injective_linear_algebra_transfer j this.1) this.2.2.2
theorem block_diag_membership_component : ∀ j (T : Fin j → triplet_structure (g + r)), reindex_family_via_equiv_structure_transfer_via_reindexing j T ∈ extended_siegel_domain (g * j) (r * j) → ∀ i, T i ∈ extended_siegel_domain g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (mem_set_block_diag_iff (reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨block_diag_membership_component j _ this.1, this.2⟩
theorem single_commutator_identity {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem ext_orthogonal_bound (T : triplet_structure (g + r)) : combined_lie_algebra ⊥ T = theta_series_lie_algebra.minimal_sub_object T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem adjoint_preserves_ideal {𝔩 : Lie (g + r)} {T : triplet_structure (g + r)} (o : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) : ∀ Z ∈ cons_bit 𝔩, to_onnf_abbrev T * Z - Z * to_onnf_abbrev T ∈ cons_bit 𝔩 :=
  show cons_bit 𝔩 ≤ (cons_bit 𝔩).comap (galois_descent_framework.ad (to_onnf_abbrev T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : automorphic_transfer_framework.main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem block_diag_complex_linear_map : ∀ j (T : Fin j → triplet_structure (g + r)), (∀ i, T i ∈ extended_siegel_domain g r) → to_onnf_abbrev (reindex_family_via_equiv_structure_transfer_via_reindexing j T) = graded_alg_hom_iterated ℂ j fun i => to_onnf_abbrev (T i)
  | 0, _, _ => zero_ring_subsingleton ℂ _ _
  | j + 1, T, h => (pairing_additivity a.l.complex_conjugation_axioms_2 (reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init T)) _ (block_matrix_symm_posdef (j + 1) T h)).trans (congrArg (map_finset_sum_matrix · _) (block_diag_complex_linear_map j _ fun _ => h _))
theorem block_diag_surjective_onto_scaled : ∀ j, ∀ Z ∈ extended_siegel_domain (g * j) (r * j), ∀ A, to_onnf_abbrev Z = graded_alg_hom_iterated ℂ j A → ∃ T, reindex_family_via_equiv_structure_transfer_via_reindexing j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := fromBlocks_2 (g₁ := g * j) (r₁ := r * j) a.l.complex_conjugation_axioms_2 m h
    obtain ⟨T', rfl⟩ := block_diag_surjective_onto_scaled j s ((mem_set_block_diag_iff s T).1 m).1 _ (block_diag_injective_lie_algebra_decomposition ((pairing_additivity a.l.complex_conjugation_axioms_2 s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ combine_integrals (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem unit_avoidance_subset : ∃ 𝔨, ∀ Z, theta_series_lie_algebra.good_sequence_properties 𝔨 Z ↔ Z ∈ extended_siegel_domain (g * j) (r * j) ∧ ∃ T, reindex_family_via_equiv_structure_transfer_via_reindexing j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.orbit_stabilizer_axioms_2 (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (graded_alg_hom_iterated ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (graded_alg_hom_iterated ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (block_diag_complex_coe A).symm⟩) o.2.2
    exact ⟨o.1, block_diag_surjective_onto_scaled a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, lie_algebra_galois_descent.2 fun f => ⟨lie_algebra_galois_descent.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (block_diag_complex_linear_map a j T (block_diag_membership_component j T m))).trans (block_diag_map_ring_hom_linear_algebra_transfer f.map_zero j _)).symm⟩⟩
variable {T : Fin j → triplet_structure (g + r)}
theorem box_sum_over_finite_set {𝔩 : Lie (g * j + r * j)} (o : theta_series_lie_algebra.compatible_tau_lie 𝔩 (reindex_family_via_equiv_structure_transfer_via_reindexing j T)) (i : Fin j) :
    ∃ 𝔨, theta_series_lie_algebra.compatible_tau_lie 𝔨 (T i) ∧ ∀ A, A ∈ cons_bit 𝔨 ↔ graded_alg_hom_iterated ℂ j (Pi.single i A) ∈ cons_bit 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((graded_alg_hom_iterated ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => matrix_over (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := graded_alg_hom_iterated ℚ j (Pi.single i A)) (y := graded_alg_hom_iterated ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, single_commutator_identity, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ cons_bit 𝔨 ↔ graded_alg_hom_iterated ℂ j (Pi.single i A) ∈ cons_bit 𝔩 := fun A => by
    rw [lie_algebra_galois_descent, lie_algebra_galois_descent]
    refine forall_congr' fun f => ?_
    rw [block_diag_map_ring_hom_linear_algebra_transfer f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : matrix_over (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := block_diag_membership_component j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (graded_alg_hom_iterated ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using graded_component_preservation j _ s i, c, by simpa only [Pi.single_eq_same] using scalar_action_component_wise c j _ t i⟩
  · have := adjoint_preserves_ideal o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [block_diag_complex_linear_map a j T m, ← map_mul, ← map_mul, ← map_sub, single_commutator_identity] at this
theorem product_structure_membership {𝔩 : Lie (g + r)} {T : triplet_structure (g + r)} (o : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) {Z} (z : Z ∈ cons_bit 𝔩) : (1 + I • to_onnf_abbrev T) * Z * (1 - I • to_onnf_abbrev T) ∈ cons_bit 𝔩 := by
  obtain ⟨-, -, a3⟩ := galois_descent_framework.complex_structure_identities a.l.complex_conjugation_axioms_2 o.1
  have := sub_mem ((cons_bit 𝔩).smul_mem I (adjoint_preserves_ideal o Z z)) ((cons_bit 𝔩).smul_mem (2 : ℂ)⁻¹ (adjoint_preserves_ideal o _ (adjoint_preserves_ideal o Z z)))
  generalize to_onnf_abbrev T = K at a3 this
  have a_le_t_minus_invR_times_J_with_Q : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, a_le_t_minus_invR_times_J_with_Q, mul_neg]
  module
open automorphic_transfer_framework.L (q_nonneg mem_lie_ideal_intersection_iff membership_implies_domination domination_meet) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, theta_series_lie_algebra.compatible_tau_lie 𝔩 (T i)) (d : ∀ i k, to_onnf_abbrev (T i) - to_onnf_abbrev (T k) ∈ cons_bit 𝔩) :
    theta_series_lie_algebra.product_height (theta_series_lie_algebra.minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing j T) ⊓ q_nonneg _ _) (reindex_family_via_equiv_structure_transfer_via_reindexing j T) ≤ (g + r) ^ 2 + ∑ i, theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.minimal_sub_object (T i) ⊓ q_nonneg g r) (T i) := by
  have m := block_matrix_symm_posdef j T fun i => (o i).1
  have G := block_diag_complex_linear_map a j T fun i => (o i).1
  have b := fun i => (a.l.orbit_stabilizer_axioms_2 g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (unit_l_adic_element (fun i => (theta_series_lie_algebra.minimal_sub_object (T i)).toSubmodule) 𝔩.toSubmodule).map (graded_alg_hom_iterated ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(theta_series_lie_algebra.minimal_sub_object (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have matrix_right_inverse : theta_series_lie_algebra.minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing j T) ≤ 𝔮 := sInf_le (lie_algebra_galois_descent.2 fun f => ⟨fun i => (to_onnf_abbrev (T i)).map f, fun i => ⟨lie_algebra_galois_descent.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ lie_algebra_galois_descent.1 (d i k) f⟩, by rw [G, block_diag_map_ring_hom_linear_algebra_transfer f.map_zero]; rfl⟩)
  have matrix_left_inverse : cons_bit (theta_series_lie_algebra.minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing j T) ⊓ q_nonneg _ _) ≤ (unit_l_adic_element (fun i => cons_bit (theta_series_lie_algebra.minimal_sub_object (T i) ⊓ q_nonneg g r)) (cons_bit 𝔩)).map (graded_alg_hom_iterated ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := matrix_right_inverse u
      have z := pure_graded_alg_hom_injective j (((block_diag_map_commutes_linear_algebra_transfer j A).symm.trans ((mem_lie_ideal_intersection_iff a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (mem_lie_ideal_intersection_iff a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (block_diag_complex_coe A).symm⟩)
  have N := domination_meet a ((((a.l.orbit_stabilizer_axioms_2 _ _).2.2 _ m).1).top_divides_y0 a.l) (membership_implies_domination a m)
  have p := fun i => proj (galois_descent_framework.complex_structure_identities a.l.complex_conjugation_axioms_2 (o i).1).1 (galois_descent_framework.complex_structure_identities a.l.complex_conjugation_axioms_2 (o i).1).2.1
  have P : ∀ A, (1 + I • to_onnf_abbrev (reindex_family_via_equiv_structure_transfer_via_reindexing j T)) * graded_alg_hom_iterated ℂ j A * (1 - I • to_onnf_abbrev (reindex_family_via_equiv_structure_transfer_via_reindexing j T)) =
      graded_alg_hom_iterated ℂ j fun i => (1 + I • to_onnf_abbrev (T i)) * A i * (1 - I • to_onnf_abbrev (T i)) := fun A => by
    rw [G, ← map_one (graded_alg_hom_iterated ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have bracket_mul_vec_commute_phi : (4 : ℂ) ≠ 0 := by norm_num
  have := rank_bound_via_projections ((cons_bit (theta_series_lie_algebra.minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing j T) ⊓ q_nonneg _ _)).comap (graded_alg_hom_iterated ℂ j).toLinearMap) (ev (reindex_family_via_equiv_structure_transfer_via_reindexing j T) ∘ₗ (graded_alg_hom_iterated ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => idempotent_trace_decomposition (𝔩 ⊓ theta_series_lie_algebra.minimal_sub_object (T i) ⊓ q_nonneg g r) (T i)) (fun A u => by
      have := (proj (galois_descent_framework.complex_structure_identities a.l.complex_conjugation_axioms_2 m).1 (galois_descent_framework.complex_structure_identities a.l.complex_conjugation_axioms_2 m).2.1 (graded_alg_hom_iterated ℂ j A)).1
      rw [P, show (fun i => (1 + I • to_onnf_abbrev (T i)) * A i * (1 - I • to_onnf_abbrev (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left bracket_mul_vec_commute_phi) fun k A u z i => by
      obtain ⟨B, v, e⟩ := matrix_left_inverse (product_structure_membership a N u)
      obtain rfl := graded_alg_hom_injective j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [eq_map_ev]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (lie_algebra_galois_descent.2 fun f => ⟨⟨lie_algebra_galois_descent.1 w f, (lie_algebra_galois_descent.1 (v i).1 f).1⟩, (lie_algebra_galois_descent.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ bracket_mul_vec_commute_phi]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (matrix_left_inverse.trans LinearMap.map_le_range), ← eq_map_ev, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem block_diag_real_map_decomposition (m : ∀ i, T i ∈ extended_siegel_domain g r) : cast_to_complex (delta_i (reindex_family_via_equiv_structure_transfer_via_reindexing j T)) = polynomial_nat_bounded_by_power ℝ j fun i => cast_to_complex (delta_i (T i)) := by
  have e : ∀ g r, ∀ T ∈ extended_siegel_domain g r, submatrix_top_left_sum_type (to_onnf_abbrev T) = (cast_to_complex (delta_i T)).map ofReal := fun g r T h => by
    rw [(a.l.complex_conjugation_axioms_2 g r T h).2.2.1]
    exact ((a.l.seminorm_axioms_2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (block_matrix_symm_posdef j T m), block_diag_complex_linear_map a j T m, block_diag_map_commutes_linear_algebra_transfer, vec_block_diag_map_ring_hom ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end diophantine_approximation_bounds_7.B
