import Proofs.lie_ideal_killing_form
import Proofs.p_adic_matrix_ring_hom
import Proofs.dual_pair_diagonalization
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.TransferData
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties W
open matrix_quadratic_form_bounds (matrix_over toR cast_to_complex)
open p_adic_galois_framework (fixed_weight_structure)
open Lie (commutator_x)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : structure_alt_jac n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem adjoin_map_mem_subalgebra (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem block_embed_map_commutes [CharZero K] [CharZero K'] (f : K →+* K') (ρ : vec_2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : vec_2 n K) :
    (block_embed ρ K x).map f = block_embed ρ K' (f ∘ x) := by
  ext i j; simp [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem map_subtype_zero_iff (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def polynomial_nat_bounded_by_power (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from map_subtype_zero_iff f c x ▸ W.smul_mem _ p
theorem comap_mem_of_eq {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ polynomial_nat_bounded_by_power f W := show f ∘ x ∈ W from e ▸ m
theorem complex_embedding_of_rational_vector [CharZero K] (f : K →+* ℂ) (x : vec_2 n ℚ) : (f ∘ fun i => (x i : K)) = unit_conjugate (int_to_rat_coe x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem complexification_of_lie_element {U : nat_le_mul_class n} {x} (m : x ∈ U) : unit_conjugate (int_to_rat_coe x) ∈ cons_bit U := Submodule.subset_span ⟨x, m, rfl⟩
theorem orthogonal_antitone {U V : nat_le_mul_class n} (h : U ≤ V) : cons_bit U ≤ cons_bit V := span_le_iff fun _ m => complexification_of_lie_element (h m)
theorem sq_le_diag_times_quadratic_form {M : Type} [AddCommGroup M] [Module ℂ M] {U V : nat_le_mul_class n} (B : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (unit_conjugate (int_to_rat_coe x)) (unit_conjugate (int_to_rat_coe z)) = 0) : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit V, B x z = 0 := fun x a _ b =>
  span_le_iff (W := LinearMap.ker (B x)) (fun z b => span_le_iff (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def ad_left_mulVec_bilinear : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ := mulVecBilin ℂ ℂ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ
theorem ad_compatibility_with_scalar_extension (x z : vec_2 n ℚ) : ad L ℂ (unit_conjugate (int_to_rat_coe x)) *ᵥ unit_conjugate (int_to_rat_coe z) = unit_conjugate (int_to_rat_coe (ad L ℚ x *ᵥ z)) := by rw [← ad_real_mulVec_coe, adjoint_action_complex_compat, commutator_x]
theorem span_orthogonality_from_subspace {U V : nat_le_mul_class n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit V, ad L ℂ x *ᵥ z = 0 :=
  sq_le_diag_times_quadratic_form (ad_left_mulVec_bilinear L) fun x a z b => (ad_compatibility_with_scalar_extension x z).trans (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, h x a z b, neg_zero, cast_hom_composition]; exact funext fun _ => Rat.cast_zero)
theorem h_implies_conclusion {V : theta_function_properties_trace_identities_and_valuation_bounds n ℂ} (h : is_killing_subalgebra L V) : splits_at_roots L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (ad_antisymmetric_simultaneous_diagonalization_lie (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g} {i : matrix_over g ℚ}
theorem rational_commutator_identity_extends_to_complex (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U,
    block_embed ρ ℂ (ad D.L ℂ x *ᵥ z) = block_embed ρ ℂ x * block_embed ρ ℂ z - block_embed ρ ℂ z * block_embed ρ ℂ x := fun x a z b => sub_eq_zero.1
  (sq_le_diag_times_quadratic_form ((ad_left_mulVec_bilinear D.L).compr₂ (block_embed ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (matrix_over g ℂ) - (LinearMap.mul ℂ _).flip) (block_embed ρ ℂ) (block_embed ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change block_embed ρ ℂ (ad D.L ℂ _ *ᵥ _) = block_embed ρ ℂ _ * block_embed ρ ℂ _ - block_embed ρ ℂ _ * block_embed ρ ℂ _
      rw [ad_compatibility_with_scalar_extension]; simp only [cast_hom_composition, representation_to_matrix_rational, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem commutator_relation_preserved_under_field_map [CharZero K] (f : K →+* ℂ) {Λ : matrix_over g K} {w : vec_2 D.n K} (h : ∀ x ∈ U, Λ * block_embed ρ K (fun i => x i) -
    block_embed ρ K (fun i => x i) * Λ = block_embed ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ cons_bit U,
      Λ.map f * block_embed ρ ℂ x - block_embed ρ ℂ x * Λ.map f = block_embed ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  span_le_iff (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ block_embed ρ ℂ) (block_embed ρ ℂ ∘ₗ ad_left_mulVec_bilinear D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, block_embed_map_commutes, ad_L_mul_map_ring_hom, complex_embedding_of_rational_vector] at this
    exact this
theorem map_mulVec_rational_matrix (φ : ℂ →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (x : vec_2 n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem vanishing_by_trace_condition (h : y ∈ D.X) (t : ∀ b ∈ real_span_lie U, ad D.L ℝ y *ᵥ b ∈ real_span_lie U) (x : vec_2 D.n ℂ) (p : ∀ b ∈ cons_bit U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ cons_bit U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ real_span_lie (D.exists_commute U), ad D.L ℝ y *ᵥ z ∈ real_span_lie (D.exists_commute U) := fun z m => mem_span_iff_ad_zero.2 fun b o => by
    rw [twisted_discriminant, mem_span_iff_ad_zero.1 m b o, mem_span_iff_ad_zero.1 m _ (ad_antisymmetric_simultaneous_diagonalization_lie (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : int_to_rat_coe (φ ∘ x) ∈ real_span_lie (D.exists_commute U) := coe_mem_real_span (mem_iff_ad_zero.2 fun b o => by
    rw [← map_mulVec_rational_matrix, map_ad_map, show Rat.castHom ℂ ∘ b = unit_conjugate (int_to_rat_coe b) from (cast_hom_composition b).symm, p _ (complexification_of_lie_element o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (negative_definiteness_on_X h n).ne ?_ : int_to_rat_coe (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (real_span_le_iff (W := LinearMap.ker (dotProductBilin ℝ ℝ (int_to_rat_coe (φ ∘ x)) ∘ₗ (transpose_relation D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (ad_L_action_identity (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((ad_trace_bilinear_form _ _).trans (q _ fun b u => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2
    (span_orthogonality_from_subspace (fun x a z b => mem_iff_ad_zero.1 a z b) _ (complexification_of_lie_element o) b u))))
  change int_to_rat_coe (φ ∘ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe w = 0
  rw [show transpose_relation D.L ℂ *ᵥ unit_conjugate (int_to_rat_coe w) = fun i => ((transpose_relation D.L ℚ *ᵥ w) i : ℂ) by ext; simp [transpose_relation, mulVec, dotProduct, unit_conjugate, int_to_rat_coe]] at this
  rw [show transpose_relation D.L ℝ *ᵥ int_to_rat_coe w = fun i => ((transpose_relation D.L ℚ *ᵥ w) i : ℝ) by ext; simp [transpose_relation, mulVec, dotProduct, int_to_rat_coe]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, int_to_rat_coe] using this
theorem central_element_commutativity_admissible_automorphism_and_complexification (h : submodule_extension_structure y U ρ τ i) : ∀ x ∈ cons_bit U, i.map Rat.cast * block_embed ρ ℂ x = block_embed ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((commutator_relation_preserved_under_field_map (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec, map_zero, representation_to_matrix_rational]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : vec_2 D.n ℚ) = 0 from funext fun _ => map_zero _, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, map_zero]))
theorem adjoin_membership_preservation (h : submodule_extension_structure y U ρ τ i) {m : ℕ} {σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ} (s : is_toric_image_set y U σ) {S : Set (vec_2 D.n ℂ)} (l : S ⊆ cons_bit U) {x}
    (a : x ∈ cons_bit U) (b : block_embed ρ ℂ x ∈ Algebra.adjoin ℂ (block_embed ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (unit_conjugate (int_to_rat_coe x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ cons_bit U, ∃ p, F p = block_embed ρ ℂ x ∧ F' p = σ x := fun x a => (span_le_iff (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((block_embed ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (cast_hom_composition x)).trans (representation_to_matrix_rational ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← representation_to_matrix_rational, ← cast_hom_composition]; exact central_element_commutativity_admissible_automorphism_and_complexification h _ (complexification_of_lie_element x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have pair_element : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (block_embed ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, pair_element, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem mem_wt_iff_eigenvalue (h : y ∈ D.X) {x : vec_2 D.n ℂ} : D.filter_add_step y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • unit_conjugate y) *ᵥ x = x ∨ ad D.L ℂ (I • unit_conjugate y) *ᵥ x = -x := by
  have c := real_vector_in_range (pt_maps_omega_to_X h)
  rw [via_exponential, pm_via_exponential, ad_smul_linear_bilinear_symplectic_bounds, ← adjoin_matrix, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, h_times_p_plus_identity c, e]) (p_adic_field_data.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [p_plus, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [p_minus, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def log_house {V : theta_function_properties_trace_identities_and_valuation_bounds n ℂ} (s : Lie.Sub L V) (σ : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : block_extract_lower_right s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem ad_L_omega_commutes_with_element {ω} (o : ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D) (z v : vec_2 D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine span_le_iff (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))
    (fun q _ => ?_) (lie_algebra_galois_descent.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← complex_embedding_of_rational_vector (Rat.castHom ℂ), ← map_ad_map, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem witt_trunc_lift (t : fixed_weight_structure) (x : vec_2 n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem uniform_ball (hy : y ∈ D.X) (t : fixed_weight_structure) (z : vec_2 D.n ℂ) : commutator_x D.L ℂ (t ∘ (I • unit_conjugate y)) (commutator_x D.L ℂ (t ∘ (I • unit_conjugate y))
    (commutator_x D.L ℂ (t ∘ (I • unit_conjugate y)) z)) = commutator_x D.L ℂ (t ∘ (I • unit_conjugate y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (real_vector_in_range (pt_maps_omega_to_X hy))
  simp only [adjoin_matrix, ← ad_smul_linear_bilinear_symplectic_bounds, ← mulVec_mulVec] at this
  change t ∘ commutator_x _ _ _ (commutator_x _ _ _ (commutator_x _ _ _ _)) = t ∘ commutator_x _ _ _ _ at this
  simpa only [group_action_preserves_bracket, witt_trunc_lift] using this
theorem list_prod_in_group {Z E H V W : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ} (a1_2 : is_killing_subalgebra D.L V) (s : good_tuple_structure_polynomial_representation_and_determinant_solvers (𝔤 := G D.L ℂ) Z E H (block_extract_lower_right a1_2.1)) (derivation_mul_valuation_bound_valuation_quadratic_form_bounds : cons_bit U = Z ⊔ (E ⊔ V)) (t : fixed_weight_structure)
    {l : List (sq_matrix D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ cons_bit U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (choice_q_H_pi_bound : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * adjoin_matrix D.L (unit_conjugate y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    admissible_automorphism (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) (block_extract_lower_right a1_2.1) α ∧
    admissible_automorphism (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) (block_extract_lower_right a1_2.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, commutator_x D.L ℂ (α (t ∘ (I • unit_conjugate y))) w ∈ W := by
  have := a1_2.transpose_relation
  let ψ : sq_matrix D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ cons_bit U, ad D.L ℂ x ^ 3 = 0 →
      admissible_automorphism (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) (block_extract_lower_right a1_2.1) (ψ (truncated_expansion (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (map_ad_map (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (truncated_expansion (ad D.L ℂ Z)) z = truncated_expansion (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [truncated_expansion, truncated_expansion, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, map_ad_map, map_inv₀, map_ofNat]; rfl)
    refine s.property_downward (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.le (ring_equiv_preserves_span_integer_matrix_properties t p)) (fun z : vec_2 D.n ℂ => ?_) (fun z : vec_2 D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [truncated_expansion, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (nilpotent_adjugate_in_group q').commutator_x u v
  obtain ⟨g', e, o, i_two_ge_one, inv_gamma_mul_eq_one⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ parabolic_automorphism_structure D.L A ∧
    admissible_automorphism (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) (block_extract_lower_right a1_2.1) (ψ A) ∧
    admissible_automorphism (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) (block_extract_lower_right a1_2.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.map_submodule_by_linear p', map_mul ψ B' A' ▸ q'.mul s.map_submodule_by_linear q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ admissible_automorphism.one_2, map_one ψ ▸ admissible_automorphism.one_2⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, truncated_expansion_inverse q, nilpotent_adjugate_in_group q, k Z p q, ad_negation_simultaneous_diagonalization_lie (L := D.L) Z ▸ k _ (neg_mem p) (by rw [ad_negation_simultaneous_diagonalization_lie, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, i_two_ge_one, inv_gamma_mul_eq_one, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := choice_q_H_pi_bound _ ((witt_trunc_lift t z).symm ▸ p)
  rw [inv_eq_right_inv e, adjoin_matrix, ← ad_smul_linear_bilinear_symplectic_bounds, ← o.ad_linear_expansion e, ← commutator_x, group_action_preserves_bracket, witt_trunc_lift] at this
  exact Set.mem_of_eq_of_mem (congrArg (commutator_x D.L ℂ · z) (ring_hom_map_matVec_mul (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem lift_concat (fx : uniform_conjugation_bound) (f_i_nonzero : ∀ c : ℂ, (∀ σ : fixed_weight_structure, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : nat_le_mul_class D.n} (d : structure_block_decomposition y U 𝔢)
    (m : D.minimal_sub_object y = twist_unit y ⊔ D.shift_deriv (D.minimal_sub_object y)) (ke : splits_at_roots D.L (cons_bit 𝔢)) (metric_det_is_unit : splits_at_roots D.L (cons_bit U)) (h : submodule_extension_structure y U ρ τ i) {H : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ cons_bit (D.minimal_sub_object y))
    (rk : ∀ x ∈ 𝔢, unit_conjugate (int_to_rat_coe x) ∈ Submodule.span ℂ {b | ∃ ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ cons_bit (D.shift_deriv (D.minimal_sub_object y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : fixed_weight_structure, ∃ l : List (sq_matrix D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ cons_bit (D.minimal_sub_object y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * adjoin_matrix D.L (unit_conjugate y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (matrix_over g ℂ)) (B : Subalgebra ℂ (matrix_over g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : fixed_weight_structure, ∀ a ∈ N, a.map t ∈ N) → (cast_to_complex τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ cons_bit U, Λ * block_embed ρ ℂ z - block_embed ρ ℂ z * Λ = block_embed ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ cons_bit U, block_embed ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = cons_bit (D.shift_deriv (D.minimal_sub_object y)) ⊓ (H ⊔ cons_bit (twist_unit y)) → splits_at_roots D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, commutes_with_all_tovs D.L a (cons_bit (twist_unit y) ⊔ cons_bit 𝔢 ⊔ 𝔰) → commutes_with_all_tovs D.L a (cons_bit U)) ∧ ∀ m (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ →
        ∀ x ∈ cons_bit U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(cons_bit U ⊓ (𝔰 ⊔ cons_bit 𝔢))) := by
  have hy := d.2.1.1.1
  have units_map_matrix : U ≤ D.minimal_sub_object y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ twist_unit y, ∀ z ∈ D.minimal_sub_object y, ad D.L ℚ z *ᵥ x = 0 := fun x u => mem_iff_ad_zero.1 u.2
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : cons_bit (D.minimal_sub_object y) = cons_bit (twist_unit y) ⊔ (cons_bit 𝔢 ⊔ cons_bit U) := by rw [← Ab.span_sup_distributive, ← Ab.span_sup_distributive, d.2.2.1, ← m]
  obtain ⟨w, w_of_EE_identity, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ real_span_lie (twist_unit y ⊔ 𝔢) ⊔ real_span_lie U by
    rw [← real_span_sup, sup_assoc, d.2.2.1, ← m]; exact (projection_satisfies_relation hy).2.2)
  rw [← d.2.2.1, Ab.span_sup_distributive] at ht ⊢
  rintro _ rfl
  have a1_2 := implies_killing metric_det_is_unit
  have := a1_2.transpose_relation
  have s : good_tuple_structure_polynomial_representation_and_determinant_solvers (𝔤 := G D.L ℂ) (cons_bit (twist_unit y)) (cons_bit 𝔢) H (block_extract_lower_right a1_2.1) := ⟨fun a p b q => span_orthogonality_from_subspace zc a p b (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.ge q),
    span_orthogonality_from_subspace fun x u z v => mem_iff_ad_zero.1 (d.2.2.2.1 u) z v, implies_killing ke, h1, h2.trans derivation_mul_valuation_bound_valuation_quadratic_form_bounds.le⟩
  have hom := rational_commutator_identity_extends_to_complex fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.rho_inj_on_preserved h.re.2.2.1
  have a2 : ∀ (t : fixed_weight_structure) (r : ℂ), t ∘ (r • unit_conjugate a₀) ∈ cons_bit U := fun t r => ring_equiv_preserves_span_integer_matrix_properties t (Submodule.smul_mem _ r (maps_into.2 a1))
  have w_of_WEx_identity : ∀ (t : fixed_weight_structure) (r : ℂ), t ∘ (r • unit_conjugate w) ∈ cons_bit (twist_unit y) ⊔ cons_bit 𝔢 ∧ t ∘ (r • unit_conjugate y) = t ∘ (r • unit_conjugate w) + t ∘ (r • unit_conjugate a₀) := fun t r =>
    ⟨Ab.span_sup_distributive.le (ring_equiv_preserves_span_integer_matrix_properties t (Submodule.smul_mem _ r (maps_into.2 w_of_EE_identity))), funext fun j => by simp [← congrFun e0 j, unit_conjugate, mul_add]⟩
  have key : ∀ (t : fixed_weight_structure) (r : ℂ), ∀ x ∈ cons_bit U, ad D.L ℂ (t ∘ (r • unit_conjugate y)) *ᵥ x = ad D.L ℂ (t ∘ (r • unit_conjugate a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (w_of_WEx_identity t r).2).trans (s.evaluate_over_D.eq (w_of_WEx_identity t r).1 p _)
  have sc : ∀ (t : fixed_weight_structure) (r : ℂ), t ∘ (r • unit_conjugate a₀) = t (r * -I) • t ∘ (I • unit_conjugate a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * unit_conjugate a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : fixed_weight_structure → block_extract_lower_right a1_2.1 := fun t => ⟨_, a2 t I⟩
  have iterated_power_tower_bounded_height_finiteness : ∀ t : fixed_weight_structure, ∀ x (p : x ∈ cons_bit U), D.filter_add_step y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, ring_equiv_preserves_span_integer_matrix_properties t p⟩ : block_extract_lower_right a1_2.1)⁆ = ⟨_, ring_equiv_preserves_span_integer_matrix_properties t p⟩ ∨
      ⁅a t, (⟨_, ring_equiv_preserves_span_integer_matrix_properties t p⟩ : block_extract_lower_right a1_2.1)⁆ = -⟨_, ring_equiv_preserves_span_integer_matrix_properties t p⟩ := fun t x p => by
    have e := (group_action_preserves_bracket t _ _).trans (key t I _ (ring_equiv_preserves_span_integer_matrix_properties t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (mem_wt_iff_eigenvalue hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ) (p : is_toric_image_set y U σ), weight_data_structure_analytic_structural_axioms (Set.range a) (log_house a1_2.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ cons_bit U, x = ⟨_, ring_equiv_preserves_span_integer_matrix_properties t u⟩ := ⟨_, ring_equiv_preserves_span_integer_matrix_properties t.symm x.2, Subtype.ext (witt_trunc_lift t _).symm⟩
      exact (p x u).2 ((iterated_power_tower_bounded_height_finiteness t x u).2 e) t
  let c : fixed_weight_structure → matrix_over g ℂ := fun t => (cast_to_complex τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - block_embed ρ ℂ (t ∘ ((2 : ℂ) • unit_conjugate a₀))
  have c1 : ∀ t : fixed_weight_structure, c t ∈ Algebra.adjoin ℂ {block_embed ρ ℂ (t ∘ (I • unit_conjugate a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, block_embed ρ ℂ (t ∘ (r • unit_conjugate a₀)) ∈ Algebra.adjoin ℂ {block_embed ρ ℂ (t ∘ (I • unit_conjugate a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (adjoin_map_mem_subalgebra _ ?_ (h.cast_to_complex a₀ a1 (sub_eq_of_eq_add e0.symm ▸ real_span_mono.2 (sup_le
      (fun x u => mem_iff_ad_zero.2 fun z v => zc x u z (units_map_matrix v)) d.2.2.2.1) w_of_EE_identity))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((block_embed_map_commutes _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ cons_bit U, Commute (block_embed ρ ℂ x) (c t) := fun t x p => by
    have := commutator_relation_preserved_under_field_map ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.commutator_identity_lifted h.re (coe_mem_real_span p)).trans (by
      rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • unit_conjugate y) from funext fun _ => congrArg t (by simp [unit_conjugate]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have combined_param : ∀ x ∈ cons_bit U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (block_embed ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have inverse_jacobian_column : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (combined_param _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [central_element_commutativity_admissible_automorphism_and_complexification h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (index_type_constructor fx s ((span_le_iff rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, ad_L_omega_commutes_with_element o, e⟩)) (μ := fun t : fixed_weight_structure => t ∘ (I • unit_conjugate y)) (a := a)
    (R := log_house a1_2.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (w_of_WEx_identity t I).2) (w_of_WEx_identity t I).1, uniform_ball hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.has_transition a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => list_prod_in_group a1_2 s derivation_mul_valuation_bound_valuation_quadratic_form_bounds t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => central_element_commutativity_admissible_automorphism_and_complexification h _ x.2) (fun x => ar ((cons_bit U).map (block_embed ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨ad_linear_map_simultaneous_diagonalization_lie D.L ℂ, fun {x y} => ad_antisymmetry_lie_algebra_adjoint_properties x y⟩ fun x p q => vanishing_by_trace_condition (U := twist_unit y ⊔ 𝔢) hy (fun b u => maps_into.1 (adjoint_action_complex_compat (L := D.L) y b ▸ Ab.span_sup_distributive.ge
      (s.lifting_with_ring_hom.sup₂ s.spectral_sum_mul_e _ (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.le (maps_into.2 (projection_satisfies_relation hy).2.2)) _ (Ab.span_sup_distributive.le (maps_into.2 u))))) x (fun b u => p b (Ab.span_sup_distributive.le u))
        fun z u => q z fun b v => u b (Ab.span_sup_distributive.ge v))
  · exact ⟨h_implies_conclusion ⟨fun a p b q => (s.has_transition a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, a1_2.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (combined_param z v p u').eq - (combined_param x u q v').eq - (inverse_jacobian_column p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, ring_equiv_preserves_span_integer_matrix_properties t u, (block_embed_map_commutes (t : ℂ →+* ℂ) ρ x).symm⟩
      (adjoin_map_mem_subalgebra (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (block_embed_map_commutes (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (cons_bit (twist_unit y)) _ _).ge (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.le (h2 v)))
    have k : ∀ z ∈ cons_bit U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero]
      refine inj (a1_2.1 x u z r) (a1_2.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.evaluate_over_D.eq o r q)))))
      linear_combination (norm := noncomm_ring) (combined_param z r p u').eq
    obtain rfl := sub_eq_zero.1 (a1_2.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := cons_bit U) σ.toLinearMap
    replace e : ∀ x : block_extract_lower_right a1_2.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (adjoin_membership_preservation h (S := Subtype.val '' (s.h_lift_zmod : Set (block_extract_lower_right a1_2.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, ring_equiv_preserves_span_integer_matrix_properties t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((iterated_power_tower_bounded_height_finiteness t x u).1 o))
  · have inverse_right_mul_eq_one := fun {x} => Submodule.mem_iInf (x := x) fun t : fixed_weight_structure => polynomial_nat_bounded_by_power (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine inverse_right_mul_eq_one.1 (atom_c_in_tight_set f_i_nonzero d.2.1 (fun u p v q => inverse_right_mul_eq_one.2 fun t => comap_mem_of_eq (group_action_preserves_bracket t u v) (b _ (l (inverse_right_mul_eq_one.1 p t)) _ (inverse_right_mul_eq_one.1 q t)))
      (fun t' u p => inverse_right_mul_eq_one.2 fun t => comap_mem_of_eq (z := t'.trans t ∘ u) rfl (inverse_right_mul_eq_one.1 p (t'.trans t))) (fun u p => inverse_right_mul_eq_one.2 fun t => ?_) p) 1
    have r := ring_equiv_preserves_span_integer_matrix_properties t (maps_into.2 (neg_mem (ad_real_span_closure d.2.1.1.2.2 u p.1)))
    refine comap_mem_of_eq (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← commutator_x, ← group_action_preserves_bracket, ← adjoint_action_complex_compat, mulVec_neg, ad_y_squared_neg_one hy p.2, neg_neg]; rfl

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.TransferData
