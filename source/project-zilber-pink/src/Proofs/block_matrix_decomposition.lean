import Proofs.rational_span_characterization
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.solution_constraints
open Matrix almost_complex_lattice_automorphic.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev exp_decay_factor (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def make_tuple : (sq_matrix n R × sq_matrix n' R) →ₐ[R] sq_matrix (n + n') R := (reindexAlgEquiv R R (exp_decay_factor n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def vec_concat {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (exp_decay_factor n n').symm
theorem bilinear_map_equality (p : sq_matrix n R × sq_matrix n' R) : make_tuple R p = reindex (exp_decay_factor n n') (exp_decay_factor n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem blockDiagAlgHom_entry (p : sq_matrix n R × sq_matrix n' R) (a b) : make_tuple R p (exp_decay_factor n n' a) (exp_decay_factor n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [bilinear_map_equality, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem sum_elim_inl_inr (a) : vec_concat x x' (exp_decay_factor n n' a) = Sum.elim x x' a := by simp only [vec_concat, Function.comp_apply, Equiv.symm_apply_apply]
theorem sum_embedding_ext {u v : Fin (n + n') → α} (h : ∀ a, u (exp_decay_factor n n' (.inl a)) = v (exp_decay_factor n n' (.inl a)))
    (h' : ∀ a, u (exp_decay_factor n n' (.inr a)) = v (exp_decay_factor n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (exp_decay_factor n n').surjective i
  exacts [h a, h' a]
theorem sumElimReindex_surjective (u : Fin (n + n') → α) : ∃ x x', u = vec_concat x x' :=
  ⟨fun a => u (exp_decay_factor n n' (.inl a)), fun a => u (exp_decay_factor n n' (.inr a)), sum_embedding_ext (fun _ => by rw [sum_elim_inl_inr]; rfl) fun _ => by rw [sum_elim_inl_inr]; rfl⟩
theorem sum_embedding_injective : vec_concat x x' = vec_concat y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [sum_elim_inl_inr, Sum.elim_inl] using congrFun h (exp_decay_factor n n' (.inl a)),
    funext fun a => by simpa only [sum_elim_inl_inr, Sum.elim_inr] using congrFun h (exp_decay_factor n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem sum_embedding_map_commutes (f : α → β) : (fun i => f (vec_concat x x' i)) = vec_concat (fun i => f (x i)) fun i => f (x' i) :=
  sum_embedding_ext (fun _ => by simp only [sum_elim_inl_inr, Sum.elim_inl]) fun _ => by simp only [sum_elim_inl_inr, Sum.elim_inr]
end
variable (R) in
def matrix_sum_linear_map : (vec_2 n R × vec_2 n' R) →ₗ[R] vec_2 (n + n') R where
  toFun p := vec_concat p.1 p.2
  map_add' _ _ := sum_embedding_ext (fun _ => by simp only [Pi.add_apply, sum_elim_inl_inr]; rfl) fun _ => by simp only [Pi.add_apply, sum_elim_inl_inr]; rfl
  map_smul' c p := (sum_embedding_map_commutes p.1 p.2 (c • ·)).symm
variable (x y : vec_2 n R) (x' y' : vec_2 n' R) (p : sq_matrix n R × sq_matrix n' R)
theorem block_diag_zero : vec_concat (0 : vec_2 n R) (0 : vec_2 n' R) = 0 := (matrix_sum_linear_map R).map_zero
theorem sum_embedding_sub : vec_concat x x' - vec_concat y y' = vec_concat (x - y) (x' - y') := ((matrix_sum_linear_map R).map_sub (x, x') (y, y')).symm
theorem sum_embedding_dot_product : vec_concat x x' ⬝ᵥ vec_concat y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (exp_decay_factor n n').sum_comp, sum_elim_inl_inr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem block_diag_mul_vec : make_tuple R p *ᵥ vec_concat x x' = vec_concat (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine sum_embedding_ext (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (exp_decay_factor n n').sum_comp, sum_elim_inl_inr, blockDiagAlgHom_entry, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem block_diag_embedding_injective : Function.Injective (make_tuple R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (exp_decay_factor n n') (exp_decay_factor n n')).injective h); Prod.ext e.1 e.2.2.2
theorem block_diag_det_block_matrix_decomposition_4 : (make_tuple R p).det = p.1.det * p.2.det := by rw [bilinear_map_equality, det_reindex_self, det_fromBlocks_zero₂₁]
theorem block_diag_trace : (make_tuple R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (exp_decay_factor n n').sum_comp, blockDiagAlgHom_entry, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem symplectic_pairing_map_ring_hom {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (make_tuple R p).map f = make_tuple S (p.1.map f, p.2.map f) := by
  rw [bilinear_map_equality, bilinear_map_equality, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem block_diag_sum_smul (M : Fin n → sq_matrix n R) (M' : Fin n' → sq_matrix n' R) :
    ∑ k, vec_concat x x' k • vec_concat (fun a => make_tuple R (M a, 0)) (fun b => make_tuple R (0, M' b)) k = make_tuple R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (exp_decay_factor n n').sum_comp, sum_elim_inl_inr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem block_diag_column_decomposition (j) : (fun k => make_tuple R p k (exp_decay_factor n n' j)) =
    vec_concat (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  sum_embedding_ext (fun _ => by rw [blockDiagAlgHom_entry, sum_elim_inl_inr]; rfl) fun _ => by rw [blockDiagAlgHom_entry, sum_elim_inl_inr]; rfl
theorem centralizer_is_scalar_pair {g : sq_matrix (n + n') R} (h : g * make_tuple R (1, 0) = make_tuple R (1, 0) * g) : ∃ p, g = make_tuple R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (exp_decay_factor n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (exp_decay_factor n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem posDef_iff_componentwise (p : sq_matrix n ℝ × sq_matrix n' ℝ) : (make_tuple ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (make_tuple ℝ p)ᴴ = make_tuple ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [bilinear_map_equality, bilinear_map_equality, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, block_diag_embedding_injective.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [block_diag_mul_vec, sum_embedding_dot_product] using h.2 (x := vec_concat v 0) fun z => e ((sum_embedding_injective _ _ _ _).1 (z.trans block_diag_zero.symm)).1
  · simpa [block_diag_mul_vec, sum_embedding_dot_product] using h.2 (x := vec_concat 0 v) fun z => e ((sum_embedding_injective _ _ _ _).1 (z.trans block_diag_zero.symm)).2
  · obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective u
    rw [block_diag_mul_vec, sum_embedding_dot_product]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, block_diag_zero])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def graph_subalgebra (L : structure_alt_jac n) (L' : structure_alt_jac n') : structure_alt_jac (n + n') where
  c := vec_concat (fun a => make_tuple ℤ (L.c a, 0)) fun b => make_tuple ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (exp_decay_factor n n').surjective i
    obtain ⟨j, rfl⟩ := (exp_decay_factor n n').surjective j
    obtain ⟨k, rfl⟩ := (exp_decay_factor n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [sum_elim_inl_inr, Sum.elim_inl, Sum.elim_inr, blockDiagAlgHom_entry] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (exp_decay_factor n n').surjective i
    obtain ⟨j, rfl⟩ := (exp_decay_factor n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [sum_elim_inl_inr, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (block_diag_column_decomposition (R := ℤ) (n := n) (n' := n') p j) k, block_diag_sum_smul,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : structure_alt_jac n} {L' : structure_alt_jac n'}
theorem ad_blockDiag_decomp : ad (graph_subalgebra L L') R (vec_concat x x') = make_tuple R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← block_diag_sum_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (sum_embedding_map_commutes _ _ fun A : sq_matrix (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [symplectic_pairing_map_ring_hom _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem basis_blockDiag_decomp : transpose_relation (graph_subalgebra L L') R = make_tuple R (transpose_relation L R, transpose_relation L' R) := matrix_bilinear_form_injective fun u v => by
  obtain ⟨a, a', rfl⟩ := sumElimReindex_surjective u
  obtain ⟨b, b', rfl⟩ := sumElimReindex_surjective v
  rw [ad_trace_bilinear_form, block_diag_mul_vec, sum_embedding_dot_product, ad_trace_bilinear_form, ad_trace_bilinear_form, ad_blockDiag_decomp, ad_blockDiag_decomp, ← map_mul, block_diag_trace]
  rfl
theorem mem_positiveCone_blockDiag (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : vec_concat x x' ∈ special_mu_set (graph_subalgebra L L') ↔ x ∈ special_mu_set L ∧ x' ∈ special_mu_set L' := by
  simp only [special_mu_set, Set.mem_ofPred_eq]
  rw [ad_blockDiag_decomp, basis_blockDiag_decomp, ← map_one (make_tuple ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    block_diag_embedding_injective.eq_iff, posDef_iff_componentwise, Prod.ext_iff]
  exact and_and_and_comm

def diag_combine (D D' : data_bundle_almost_complex_lattice_automorphic) : data_bundle_almost_complex_lattice_automorphic := ⟨D.n + D'.n, graph_subalgebra D.L D'.L, vec_concat D.y₀ D'.y₀, (mem_positiveCone_blockDiag _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : data_bundle_almost_complex_lattice_automorphic}
theorem product_domain_iff (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : vec_concat x x' ∈ (diag_combine D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : data_bundle_almost_complex_lattice_automorphic => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : data_bundle_almost_complex_lattice_automorphic => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : data_bundle_almost_complex_lattice_automorphic) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ special_mu_set D.L, ∀ b ∈ special_mu_set D'.L, Sum.elim a b ∘ f ∈ special_mu_set F.L) → vec_concat x x' ∈ (diag_combine D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (diag_combine D D')).image (fun u : vec_2 (D.n + D'.n) ℝ => fun a => u (exp_decay_factor _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => sum_elim_inl_inr _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D'.n) u
        have := (mem_positiveCone_blockDiag a b).1 (bounded_lattice_approximation.mem_limit_set_implies_in_domain hu)
        simp only [sum_elim_inl_inr]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => sum_elim_inl_inr _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (matrix_sum_linear_map ℝ) (matrix_sum_linear_map ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (mem_positiveCone_blockDiag _ _).2 ⟨bounded_lattice_approximation.mem_limit_set_implies_in_domain hu.1, bounded_lattice_approximation.mem_limit_set_implies_in_domain hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem exists_blockDiag_embedding (D D' : data_bundle_almost_complex_lattice_automorphic) : ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨diag_combine D D', exp_decay_factor _ _, fun _ _ x x' => ad_blockDiag_decomp x x', product_domain_iff⟩

def pair_height_add (γ : gl_int n) (δ : gl_int n') : gl_int (n + n') := ⟨make_tuple ℤ (γ.1, δ.1), make_tuple ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (make_tuple ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (make_tuple ℤ)⟩
theorem unit_pair_map_cast (γ : gl_int n) (δ : gl_int n') : (pair_height_add γ δ).1.map (Int.cast : ℤ → R) =
    make_tuple R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := symplectic_pairing_map_ring_hom _ _ Int.cast_zero
theorem action_pair_decompose (γ : gl_int n) (δ : gl_int n') (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : multiplicative_action_instance (pair_height_add γ δ) (vec_concat x x') = vec_concat (multiplicative_action_instance γ x) (multiplicative_action_instance δ x') := by
  rw [multiplicative_action_instance, unit_pair_map_cast, block_diag_mul_vec]; rfl
theorem congruence_pair_iff (M : ℕ) (γ : gl_int n) (δ : gl_int n') : congruent_mod_n M (pair_height_add γ δ).1 1 ↔ congruent_mod_n M γ.1 1 ∧ congruent_mod_n M δ.1 1 := by
  have e : (pair_height_add γ δ).1 - 1 = make_tuple ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (make_tuple ℤ)]; exact (map_sub (make_tuple ℤ) (γ.1, δ.1) 1).symm
  simp only [congruent_mod_n, e, (exp_decay_factor n n').surjective.forall, blockDiagAlgHom_entry, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem isometry_pair_iff (γ : gl_int D.n) (δ : gl_int D'.n) :
    preserves_structure (diag_combine D D').L (diag_combine D D').y₀ (pair_height_add γ δ) ↔ preserves_structure D.L D.y₀ γ ∧ preserves_structure D'.L D'.y₀ δ := by
  have m := fun D : data_bundle_almost_complex_lattice_automorphic => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, make_tuple ℤ (γ.1, δ.1) * ad (graph_subalgebra D.L D'.L) ℤ (vec_concat a b) = ad (graph_subalgebra D.L D'.L) ℤ (make_tuple ℤ (γ.1, δ.1) *ᵥ vec_concat a b) * make_tuple ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [block_diag_mul_vec, ad_blockDiag_decomp, ad_blockDiag_decomp, ← map_mul, ← map_mul, block_diag_embedding_injective.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, vec_concat a b ∈ multiplicative_action_instance (pair_height_add γ δ) '' (diag_combine D D').X ↔ a ∈ multiplicative_action_instance γ '' D.X ∧ b ∈ multiplicative_action_instance δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D'.n) u
      rw [action_pair_decompose, sum_embedding_injective] at e
      exact ⟨⟨v, ((product_domain_iff v w).1 hu).1, e.1⟩, w, ((product_domain_iff v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, boolean_component_weight, rfl⟩, w, hw, rfl⟩
      exact ⟨vec_concat v w, (product_domain_iff v w).2 ⟨boolean_component_weight, hw⟩, action_pair_decompose γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (product_domain_iff a b)
    have ring_int_embedding := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, ring_int_embedding.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨ring_int_embedding.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (product_domain_iff a b).symm
theorem commute_idempotent_unit {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {ε g g' : sq_matrix n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : parabolic_automorphism_structure L g) (e : g * g' = 1) (c : congruent_mod_n 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (cast_vec_int_to_rat u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, cast_vec_int_to_rat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_L_injective_char_zero left_kernel_of_one_minus_eps (a₁ := cast_vec_int_to_rat u) (a₂ := cast_vec_int_to_rat v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.ad_linear_expansion e, (hε _).2, (hg.action_preserves_membership e).ad_linear_expansion e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have uniform_ball : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 uniform_ball
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have dvd_map : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, uniform_ball]⟩
  ext i j
  obtain ⟨B, hB⟩ := dvd_map (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem mem_special_subset_iff_pair (lv : F.theta_abelian_variety_heights) {M : ℕ} (h3 : 3 ∣ M) (γ : gl_int (D.n + D'.n)) :
    γ ∈ (diag_combine D D').tag_of M ↔ ∃ α ∈ D.tag_of M, ∃ β ∈ D'.tag_of M, γ = pair_height_add α β := by
  have k : ∀ α β, pair_height_add α β ∈ (diag_combine D D').tag_of M ↔ α ∈ D.tag_of M ∧ β ∈ D'.tag_of M := fun α β =>
    (((lv (diag_combine D D') M).1 _).trans ((and_congr (isometry_pair_iff α β) (congruence_pair_iff M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : gl_int (D.n + D'.n), γ ∈ (diag_combine D D').tag_of M → ∃ p, γ.1 = make_tuple ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (diag_combine D D') M).1 γ).1 h
    refine centralizer_is_scalar_pair (commute_idempotent_unit (L := graph_subalgebra D.L D'.L) (diag_combine D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective u
    simp only [block_diag_mul_vec, ad_blockDiag_decomp, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, ad_zero_simultaneous_diagonalization_lie, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((diag_combine D D').tag_of M).inv_mem h)
  have e1 : p * q = 1 := block_diag_embedding_injective (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := block_diag_embedding_injective (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = pair_height_add ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end almost_complex_lattice_automorphic.solution_constraints
