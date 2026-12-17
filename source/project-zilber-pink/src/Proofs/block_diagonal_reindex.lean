import Proofs.block_matrix_pairing_commute
import Proofs.transfer_structure_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open Matrix almost_complex_lattice_automorphic.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def make_tuple : (sq_matrix n R × sq_matrix n' R) →ₐ[R] sq_matrix m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def vec_concat {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem bilinear_map_equality (p : sq_matrix n R × sq_matrix n' R) : make_tuple R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem blockDiagAlgHom_entry (p : sq_matrix n R × sq_matrix n' R) (a b) : make_tuple R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [bilinear_map_equality, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem sum_elim_inl_inr (a) : vec_concat e x x' (e a) = Sum.elim x x' a := by simp only [vec_concat, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem sum_embedding_ext {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem sumElimReindex_inl_recovers_x : (fun i => vec_concat e x x' (e (.inl i))) = x := funext fun _ => sum_elim_inl_inr _ _ _
theorem sumElimReindex_inr_recovers_xprime : (fun i => vec_concat e x x' (e (.inr i))) = x' := funext fun _ => sum_elim_inl_inr _ _ _
variable (e) in
theorem sumElimReindex_surjective (u : Fin m → α) : ∃ x x', u = vec_concat e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), sum_embedding_ext e (fun _ => by rw [sum_elim_inl_inr]; rfl) fun _ => by rw [sum_elim_inl_inr]; rfl⟩
theorem sum_embedding_injective : vec_concat e x x' = vec_concat e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← sumElimReindex_inl_recovers_x (e := e) x x', h, sumElimReindex_inl_recovers_x], by rw [← sumElimReindex_inr_recovers_xprime (e := e) x x', h, sumElimReindex_inr_recovers_xprime]⟩, fun h => by rw [h.1, h.2]⟩
theorem sum_embedding_map_commutes (f : α → β) : (fun i => f (vec_concat e x x' i)) = vec_concat e (fun i => f (x i)) fun i => f (x' i) :=
  sum_embedding_ext e (fun _ => by simp only [sum_elim_inl_inr, Sum.elim_inl]) fun _ => by simp only [sum_elim_inl_inr, Sum.elim_inr]
end
variable (e R) in
def matrix_sum_linear_map : (vec_2 n R × vec_2 n' R) →ₗ[R] vec_2 m R where
  toFun p := vec_concat e p.1 p.2
  map_add' _ _ := sum_embedding_ext e (fun _ => by simp only [Pi.add_apply, sum_elim_inl_inr]; rfl) fun _ => by simp only [Pi.add_apply, sum_elim_inl_inr]; rfl
  map_smul' c p := (sum_embedding_map_commutes p.1 p.2 (c • ·)).symm
section
variable (x y : vec_2 n R) (x' y' : vec_2 n' R) (p : sq_matrix n R × sq_matrix n' R)
theorem block_diag_zero : vec_concat e (0 : vec_2 n R) (0 : vec_2 n' R) = 0 := (matrix_sum_linear_map R e).map_zero
theorem block_diag_add_function_class_preservation_and_block_diagonal_maps : vec_concat e x x' + vec_concat e y y' = vec_concat e (x + y) (x' + y') := ((matrix_sum_linear_map R e).map_add (x, x') (y, y')).symm
theorem sum_embedding_sub : vec_concat e x x' - vec_concat e y y' = vec_concat e (x - y) (x' - y') := ((matrix_sum_linear_map R e).map_sub (x, x') (y, y')).symm
theorem pairing_commutes_with_scalar_mul (c : R) : c • vec_concat e x x' = vec_concat e (c • x) (c • x') := ((matrix_sum_linear_map R e).map_smul c (x, x')).symm
theorem block_diag_mul_vec : make_tuple R e p *ᵥ vec_concat e x x' = vec_concat e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine sum_embedding_ext e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, sum_elim_inl_inr, blockDiagAlgHom_entry, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem block_diag_embedding_injective : Function.Injective (make_tuple R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem block_diag_det_block_matrix_decomposition_4 : (make_tuple R e p).det = p.1.det * p.2.det := by rw [bilinear_map_equality, det_reindex_self, det_fromBlocks_zero₂₁]
theorem symplectic_pairing_map_ring_hom {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (make_tuple R e p).map f = make_tuple S e (p.1.map f, p.2.map f) := by
  rw [bilinear_map_equality, bilinear_map_equality, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem centralizer_is_scalar_pair {g : sq_matrix m R} (h : g * make_tuple R e (1, 0) = make_tuple R e (1, 0) * g) : ∃ p, g = make_tuple R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem block_inverse_of_invertible_blocks {A : sq_matrix n ℂ} {B : sq_matrix n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (make_tuple ℂ e (A, B))⁻¹ = make_tuple ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (make_tuple ℂ e))
theorem block_diag_conj (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : unit_conjugate (vec_concat e x x') = vec_concat e (unit_conjugate x) (unit_conjugate x') := sum_embedding_map_commutes x x' fun t : ℝ => (t : ℂ)
theorem block_diag_rat_cast (x : vec_2 n ℚ) (x' : vec_2 n' ℚ) : int_to_rat_coe (vec_concat e x x') = vec_concat e (int_to_rat_coe x) (int_to_rat_coe x') := sum_embedding_map_commutes x x' fun t : ℚ => (t : ℝ)
theorem block_diag_int_cast (x : vec_2 n ℤ) (x' : vec_2 n' ℤ) : cast_vec_int_to_rat (vec_concat e x x') = vec_concat e (cast_vec_int_to_rat x) (cast_vec_int_to_rat x') := sum_embedding_map_commutes x x' fun t : ℤ => (t : ℚ)
theorem block_diag_equiv_mod (M : ℕ) (p q : sq_matrix n ℤ × sq_matrix n' ℤ) : congruent_mod_n M (make_tuple ℤ e p) (make_tuple ℤ e q) ↔ congruent_mod_n M p.1 q.1 ∧ congruent_mod_n M p.2 q.2 := by
  simp only [congruent_mod_n, ← map_sub, e.surjective.forall, blockDiagAlgHom_entry, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def pair_height_add (γ : gl_int n) (δ : gl_int n') : gl_int m := ⟨make_tuple ℤ e (γ.1, δ.1), make_tuple ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (make_tuple ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (make_tuple ℤ e)⟩
theorem unit_pair_map_cast (γ : gl_int n) (δ : gl_int n') : (pair_height_add e γ δ).1.map (Int.cast : ℤ → R) =
    make_tuple R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := symplectic_pairing_map_ring_hom _ _ Int.cast_zero
theorem action_pair_decompose (γ : gl_int n) (δ : gl_int n') (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : multiplicative_action_instance (pair_height_add e γ δ) (vec_concat e x x') = vec_concat e (multiplicative_action_instance γ x) (multiplicative_action_instance δ x') := by
  rw [multiplicative_action_instance, unit_pair_map_cast, block_diag_mul_vec]; rfl
theorem congruence_pair_iff (M : ℕ) (γ : gl_int n) (δ : gl_int n') : congruent_mod_n M (pair_height_add e γ δ).1 1 ↔ congruent_mod_n M γ.1 1 ∧ congruent_mod_n M δ.1 1 := by
  rw [← map_one (make_tuple ℤ e)]; exact block_diag_equiv_mod M _ _
theorem one_plus_norm_pairing_bound (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : 1 + ‖vec_concat e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖vec_concat e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [sum_elim_inl_inr]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [sum_elim_inl_inr]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem pairing_is_differentiable : Differentiable ℂ fun p : vec_2 n ℂ × vec_2 n' ℂ => vec_concat e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (matrix_sum_linear_map ℂ e)).differentiable

end almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open Matrix almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.solution_constraints (zero_mem_V)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem indicator_eq_sum {α : Type} (x : vec_2 D.n α) (x' : vec_2 D'.n α) : probability_x e x x' = vec_concat e x x' := rfl
theorem block_diag_eq_map (A : sq_matrix D.n R) (B : sq_matrix D'.n R) : reindex_family_via_equiv_structure_transfer_via_reindexing e A B = make_tuple R e (A, B) := rfl
variable (h : is_product_embedding e)
include h
theorem ad_blockDiag_decomp (x : vec_2 D.n R) (x' : vec_2 D'.n R) : ad E.L R (vec_concat e x x') = make_tuple R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem product_adjoint_mul_compat (x y : vec_2 D.n R) (x' y' : vec_2 D'.n R) :
    ad E.L R (vec_concat e x x') *ᵥ vec_concat e y y' = vec_concat e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [ad_blockDiag_decomp h, block_diag_mul_vec]
theorem product_domain_iff (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : vec_concat e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem product_basepoint_eq : E.y₀ = vec_concat e D.y₀ D'.y₀ := h.2.2
theorem isometry_pair_iff (γ : gl_int D.n) (δ : gl_int D'.n) :
    preserves_structure E.L E.y₀ (pair_height_add e γ δ) ↔ preserves_structure D.L D.y₀ γ ∧ preserves_structure D'.L D'.y₀ δ := by
  have k : ∀ a b, make_tuple ℤ e (γ.1, δ.1) * ad E.L ℤ (vec_concat e a b) = ad E.L ℤ (make_tuple ℤ e (γ.1, δ.1) *ᵥ vec_concat e a b) * make_tuple ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [block_diag_mul_vec, ad_blockDiag_decomp h, ad_blockDiag_decomp h, ← map_mul, ← map_mul, block_diag_embedding_injective.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, vec_concat e a b ∈ multiplicative_action_instance (pair_height_add e γ δ) '' E.X ↔ a ∈ multiplicative_action_instance γ '' D.X ∧ b ∈ multiplicative_action_instance δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective e u
      rw [action_pair_decompose, sum_embedding_injective] at q
      exact ⟨⟨v, ((product_domain_iff h v w).1 hu).1, q.1⟩, w, ((product_domain_iff h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, boolean_component_weight, rfl⟩, w, hw, rfl⟩
      exact ⟨vec_concat e v w, (product_domain_iff h v w).2 ⟨boolean_component_weight, hw⟩, action_pair_decompose γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (product_domain_iff h a b)
    have ring_int_embedding := (j _ _).2 ⟨zero_mem_V D, zero_mem_V D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, ring_int_embedding.2⟩).1, fun s => ((j a _).2 ⟨s, zero_mem_V D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨ring_int_embedding.1, s⟩).2, fun s => ((j _ b).2 ⟨zero_mem_V D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (product_domain_iff h a b).symm
theorem mem_special_subset_iff_pair (lv : F.theta_abelian_variety_heights) {M : ℕ} (h3 : 3 ∣ M) (γ : gl_int E.n) :
    γ ∈ E.tag_of M ↔ ∃ α ∈ D.tag_of M, ∃ β ∈ D'.tag_of M, γ = pair_height_add e α β := by
  have k : ∀ α β, pair_height_add e α β ∈ E.tag_of M ↔ α ∈ D.tag_of M ∧ β ∈ D'.tag_of M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (isometry_pair_iff h α β) (congruence_pair_iff M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : gl_int E.n, γ ∈ E.tag_of M → ∃ p, γ.1 = make_tuple ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine centralizer_is_scalar_pair (solution_constraints.commute_idempotent_unit (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective e u
    simp only [block_diag_mul_vec, ad_blockDiag_decomp h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, ad_zero_simultaneous_diagonalization_lie, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.tag_of M).inv_mem t)
  have e1 : p * q = 1 := block_diag_embedding_injective (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := block_diag_embedding_injective (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = pair_height_add e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem product_compat (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : E.embed_right_real (vec_concat e x x') = make_tuple ℂ e (D.embed_right_real x, D'.embed_right_real x') :=
  (congrArg (ad E.L ℂ) (block_diag_conj x x')).trans (ad_blockDiag_decomp h _ _)
theorem product_pm_compat (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : E.pm (vec_concat e x x') = make_tuple ℂ e (D.pm x, D'.pm x') := by
  rw [data_bundle_almost_complex_lattice_automorphic.pm, product_compat h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem real_valuation_commutes_with_pair_map (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : E.filter_add_step (vec_concat e x x') = make_tuple ℂ e (D.filter_add_step x, D'.filter_add_step x') := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, product_compat h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem product_map_commutes_with_e2 (x : vec_2 D.n ℂ) (x' : vec_2 D'.n ℂ) : E.e2 (vec_concat e x x') = make_tuple ℂ e (D.e2 x, D'.e2 x') := by
  rw [data_bundle_almost_complex_lattice_automorphic.e2, ad_blockDiag_decomp h, ← map_pow, ← map_smul, ← map_one (make_tuple ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.arc_relation_property) {y x : vec_2 D.n ℝ} {y' x' : vec_2 D'.n ℝ}
include ch
theorem product_map_commutes_with_co (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (vec_concat e y y') (vec_concat e x x') = vec_concat e (D.co y x) (D'.co y' x') := by
  have i := block_inverse_of_invertible_blocks (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [data_bundle_almost_complex_lattice_automorphic.co, product_pm_compat h, product_pm_compat h, block_diag_conj, ← map_one (make_tuple ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (make_tuple ℂ e (D.pm x, D'.pm x') *ᵥ vec_concat e (unit_conjugate y) (unit_conjugate y')))) i).trans ?_
  rw [block_diag_mul_vec, block_diag_mul_vec, pairing_commutes_with_scalar_mul]; rfl
theorem product_map_co_with_basepoint (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (vec_concat e x x') = vec_concat e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [product_basepoint_eq h]; exact product_map_commutes_with_co h ch (zero_mem_V D) b (zero_mem_V D') b'
theorem product_map_multiplicative (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : sq_matrix D.n ℂ) (g' : sq_matrix D'.n ℂ) :
    E.twisted_determinant (make_tuple ℂ e (g, g')) (vec_concat e x x') = D.twisted_determinant g x * D'.twisted_determinant g' x' := by
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, product_map_co_with_basepoint h ch b b', product_map_commutes_with_e2 h, product_basepoint_eq h, real_valuation_commutes_with_pair_map h, ← map_one (make_tuple ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, block_diag_det_block_matrix_decomposition_4]; rfl
omit h ch
theorem prime_span_is_prime : matrix_entries_are_polynomials_of_degree_le := fun D D' => ⟨solution_constraints.diag_combine D D', solution_constraints.exp_decay_factor _ _, fun _ _ x x' => solution_constraints.ad_blockDiag_decomp x x', solution_constraints.product_domain_iff, rfl⟩
theorem one_le_pow_2 (ch : N.arc_relation_property) (lv : F.theta_abelian_variety_heights) : direct_sum_preserves_structure := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (mem_special_subset_iff_pair h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨pair_height_add e a b, rfl⟩,
    fun _ b _ b' => ⟨product_map_co_with_basepoint h ch b b', product_map_multiplicative h ch b b'⟩⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
