import Proofs.lie_adjugation_padic_approx
import Proofs.centralizer_matrix_embedding
import Proofs.lie_algebra_embedding_2
import Proofs.bounded_lattice_approximation_2
import Proofs.orthogonality_matrix_construction
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {n : ℕ} (L : structure_alt_jac n) (S : Submodule ℂ (vec_2 n ℂ))

abbrev commutator_x (a b : vec_2 n ℂ) : vec_2 n ℂ := ad L ℂ a *ᵥ b
abbrev fixed_subfield_def (a b : vec_2 n ℂ) : ℂ := a ⬝ᵥ transpose_relation L ℂ *ᵥ b
structure bounded_sum_inductive : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, commutator_x L a b ∈ S
  affine_transform : ∀ x, (∀ a ∈ S, commutator_x L a x = 0) → ∀ a ∈ S, fixed_subfield_def L x a = 0
  inv : ∃ c : vec_2 n ℂ → vec_2 n ℂ, (∀ a b, c (commutator_x L a (c b)) = commutator_x L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, fixed_subfield_def L a (c a) = 0 → a = 0
structure idempotent_projection_properties (e : sq_matrix n ℂ) : Prop where
  id : e * e = e
  property_B_monotone_in_R : ∀ a b, fixed_subfield_def L (e *ᵥ a) b = fixed_subfield_def L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  witt_ideal : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ commutator_x L a b = commutator_x L a b
  min : ∀ W : Submodule ℂ (vec_2 n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → commutator_x L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : sq_matrix n ℂ} {a b x : vec_2 n ℂ}
theorem twisted_product_associativity (a b x : vec_2 n ℂ) : fixed_subfield_def L (commutator_x L a b) x = fixed_subfield_def L a (commutator_x L b x) := by
  rw [fixed_subfield_def, commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, ad_skew_orthogonality, neg_neg]
theorem adjoint_characterization : eᵀ * transpose_relation L ℂ = transpose_relation L ℂ * e' ↔ ∀ a b, fixed_subfield_def L (e *ᵥ a) b = fixed_subfield_def L a (e' *ᵥ b) := by
  simp only [fixed_subfield_def, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], matrix_bilinear_form_injective⟩
theorem minimal_submodule_iff_property (i : e * e = e) (s : ∀ a b, fixed_subfield_def L (e *ᵥ a) b = fixed_subfield_def L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, commutator_x L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ idempotent_projection_properties L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.witt_ideal a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace bounded_sum_inductive
variable (s : bounded_sum_inductive L S)
include s
theorem Q_to_B (h : ∀ b, fixed_subfield_def L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem bilinear_form_nondegenerate_on_S (u : a ∈ S) (h : ∀ b ∈ S, fixed_subfield_def L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, fixed_subfield_def L a x = fixed_subfield_def L b x) : a = b := sub_eq_zero.1 (s.Q_to_B fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem bilinear_form_nondegenerate_on_submodule {I : Submodule ℂ (vec_2 n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, commutator_x L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, fixed_subfield_def L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ := s.inv
  refine fun w u k => s.bilinear_form_nondegenerate_on_S (l u) (s.affine_transform w fun a v => abs_le_one_cases _ ?_)
  have := i a v w u
  rw [twisted_product_associativity, abs_le_one_cases (commutator_x L w (c (commutator_x L a w))) (by rw [c1, twisted_product_associativity]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), fixed_subfield_def,
    mulVec_zero, dotProduct_zero]
end bounded_sum_inductive
namespace idempotent_projection_properties
variable (h : idempotent_projection_properties L S e)
include h
theorem exp_decay_factor (a : vec_2 n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.exp_decay_factor v, zero_mulVec v ▸ z⟩
theorem commuting_operator_eigenvalue (T : sq_matrix n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ commutator_x L a b = commutator_x L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, c0_prime_bound⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => c0_prime_bound (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : bounded_sum_inductive L S)
include s
theorem Q_to_B (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → fixed_subfield_def L a b = 0) : a = 0 := s.Q_to_B fun b => by rw [← u, h.property_B_monotone_in_R, k _ (h.exp_decay_factor b)]
theorem multiplicative_action_instance (N : ∀ b ∈ S, commutator_x L a b ∈ S) (u : e *ᵥ b = b) : commutator_x L a b = commutator_x L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.bilinear_form_nondegenerate_on_S (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((twisted_product_associativity _ _ _).trans (Eq.symm ((twisted_product_associativity _ _ _).trans (by
      rw [h.property_B_monotone_in_R, commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie b, mulVec_neg, h.witt_ideal x v b u]))))))
theorem top_divides_y0 (N : ∀ b ∈ S, commutator_x L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ commutator_x L a b = commutator_x L a b := by
  rw [h.multiplicative_action_instance s N u, h.witt_ideal _ (h.le a) b u]
theorem special_perm_commutes_with_product (N : ∀ b ∈ S, commutator_x L a b ∈ S) (x : vec_2 n ℂ) : e *ᵥ commutator_x L a x = commutator_x L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.top_divides_y0 s N (h.exp_decay_factor x), h.property_B_monotone_in_R, h.property_B_monotone_in_R, fixed_subfield_def, fixed_subfield_def, ad_skew_orthogonality, ad_skew_orthogonality]
  exact congrArg Neg.neg ((congrArg (fixed_subfield_def L x) (h.top_divides_y0 s N (h.exp_decay_factor b)).symm).trans (h.property_B_monotone_in_R _ _).symm)
theorem hom (N : ∀ b ∈ S, commutator_x L a b ∈ S) (x : vec_2 n ℂ) : e *ᵥ commutator_x L a x = commutator_x L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.special_perm_commutes_with_product s N, h.multiplicative_action_instance s N (h.exp_decay_factor x)]
theorem bracket_orthogonal_fixed_implies_zero (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → commutator_x L b x = 0) : x = 0 :=
  s.bilinear_form_nondegenerate_on_S (u ▸ h.le x) (s.affine_transform x fun a v => (h.multiplicative_action_instance s (s.sub a v) u).trans (k _ (h.exp_decay_factor a)))
theorem exists_commute (c : ω ∈ compose_single L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ commutator_x L a b = commutator_x L a (ω *ᵥ b) := fun a b => by rw [commutator_x, commutator_x, mulVec_mulVec, mulVec_mulVec, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.bilinear_form_nondegenerate_on_S (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.affine_transform _ fun a v => by
      rw [commutator_x, mulVec_sub, sub_eq_zero]
      refine (h.special_perm_commutes_with_product s (s.sub a v) _).symm.trans ?_
      rw [commutator_x, mulVec_mulVec b, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c, ← ad_embed_eq_mapMatrix c, h.witt_ideal _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.commuting_operator_eigenvalue ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.property_B_monotone_in_R, fixed_subfield_def, centralizer_bilinear_form_symmetry c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, fixed_subfield_def,
    smul_dotProduct]
  exact congrArg _ (h.property_B_monotone_in_R _ _).symm
theorem multidim_character_sum (h' : idempotent_projection_properties L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, idempotent_projection_properties L S e → idempotent_projection_properties L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.witt_ideal a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.bracket_orthogonal_fixed_implies_zero s (h.exp_decay_factor _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.witt_ideal _ (h'.le a) b u
  rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ← commutator_x, ← h.multiplicative_action_instance s (s.sub _ (h'.le a)) u] at z
  have double_submodule_via_product : e' *ᵥ commutator_x L (e' *ᵥ a) b = commutator_x L (e' *ᵥ a) b := by
    rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, h'.witt_ideal b (u ▸ h.le b) _ (h'.exp_decay_factor a)]
  rw [← k h h' _ u1 double_submodule_via_product z, h'.property_B_monotone_in_R, h.property_B_monotone_in_R, k h' h _ double_submodule_via_product u1 z, h'.property_B_monotone_in_R]
end idempotent_projection_properties
theorem proj {M : Submodule ℂ (vec_2 n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, fixed_subfield_def L w x = 0) → w = 0) :
    ∃ e : sq_matrix n ℂ, e * e = e ∧ (∀ a b, fixed_subfield_def L (e *ᵥ a) b = fixed_subfield_def L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using orthogonal_complement_projection M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, fixed_subfield_def L z x = fixed_subfield_def L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, fixed_subfield_def, fixed_subfield_def, f2 a _ (f1 b), dot_product_symmetry, f2 b _ (f1 a), dot_product_symmetry]
theorem bounded_sum_inductive.c_vertex_element (s : bounded_sum_inductive L S) : ∃ T : Finset (sq_matrix n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ idempotent_projection_properties L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 c0_prime_bound using fun e : {e | idempotent_projection_properties L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.multidim_character_sum s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (c0_prime_bound i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | idempotent_projection_properties L S e}
  have mt : ∀ e, e ∈ {e | idempotent_projection_properties L S e}.toFinset ↔ idempotent_projection_properties L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | idempotent_projection_properties L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, commutator_x L a b ∈ V)
    (S ⊓ ⨅ e : {e | idempotent_projection_properties L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.multidim_character_sum s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.exp_decay_factor a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.special_perm_commutes_with_product s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.bilinear_form_nondegenerate_on_submodule m.1.2.1 m.1.2.2)
  have f := (minimal_submodule_iff_property e1 e2).1 m
  exact c0_prime_bound ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem col_mulVec_multiplicative {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : vec_2 n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem rational_matrix_fixed_by_sigma {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (map_ofReal_formula A).map σ = map_ofReal_formula A := Matrix.ext fun _ _ => map_ratCast σ _
theorem property_from_galois_invariance {P : vec_2 n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : vec_2 n ℂ) : P x := sigma_symm_inverse σ x ▸ h _
theorem bilinear_form_sigma_compat (a b : vec_2 n ℂ) : fixed_subfield_def L (σ ∘ a) (σ ∘ b) = σ (fixed_subfield_def L a b) := by simp [transpose_relation, mulVec, dotProduct]
theorem span_closed_under_sigma {W : nat_le_mul_class n} (h : x ∈ cons_bit W) : σ ∘ x ∈ cons_bit W :=
  lie_algebra_galois_descent.2 fun φ => lie_algebra_galois_descent.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem idempotent_projection_properties.map (h : idempotent_projection_properties L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : idempotent_projection_properties L S (e.map σ) :=
  have i : ∀ {a b : vec_2 n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => sigma_symm_inverse σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), property_from_galois_invariance σ fun a => property_from_galois_invariance σ fun b => by
    rw [← col_mulVec_multiplicative, ← col_mulVec_multiplicative, bilinear_form_sigma_compat, bilinear_form_sigma_compat, h.property_B_monotone_in_R], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    property_from_galois_invariance σ fun a => col_mulVec_multiplicative σ e a ▸ c σ _ (h.le a), property_from_galois_invariance σ fun a u => property_from_galois_invariance σ fun b v => by
      rw [commutator_x, ← sigma_commutes_with_ad_product, ← col_mulVec_multiplicative, h.witt_ideal a (c' a u) b (i ((col_mulVec_multiplicative σ e b).trans v))],
    fun W w => property_from_galois_invariance σ fun x u v d => property_from_galois_invariance σ fun b => col_mulVec_multiplicative σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, tensor_product_smul_compat σ⟩ : vec_2 n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] vec_2 n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (sigma_commutes_with_ad_product σ a b)
        (w _ (c σ a u) _ v ((col_mulVec_multiplicative σ e b).symm.trans (congrArg _ t)))) x u (i ((col_mulVec_multiplicative σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem span_le_iff {W : nat_le_mul_class n} : cons_bit W ≤ S ↔ ∀ a ∈ W, rational_to_complex_matrix_embedding n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [embedding_equals_composition_map]; rfl))
theorem set_Q_membership {W : nat_le_mul_class n} {a : vec_2 n ℚ} (h : a ∈ W) : rational_to_complex_matrix_embedding n a ∈ cons_bit W := span_le_iff.1 le_rfl a h
theorem rational_matrix_complexification_compat {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : vec_2 n ℚ) : map_ofReal_formula A *ᵥ rational_to_complex_matrix_embedding n a = rational_to_complex_matrix_embedding m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem map_le_map_mulVecLin {m : ℕ} {W : nat_le_mul_class n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (vec_2 m ℂ)} (h : ∀ a ∈ W, A *ᵥ rational_to_complex_matrix_embedding n a ∈ V) :
    ∀ a ∈ cons_bit W, A *ᵥ a ∈ V := (span_le_iff (S := V.comap A.mulVecLin)).2 h
theorem bilinear_on_spans {W : nat_le_mul_class n} (h : ∀ a ∈ W, commutator_x L (rational_to_complex_matrix_embedding n a) b ∈ S) : ∀ a ∈ cons_bit W, commutator_x L a b ∈ S := fun a u => by
  rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie]
  exact neg_mem (map_le_map_mulVecLin (fun a v => by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (h a v)) a u)
theorem bracket_span_closure {V W W' : nat_le_mul_class n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ cons_bit V, ∀ b ∈ cons_bit W, commutator_x L a b ∈ cons_bit W' :=
  fun a u b v => bilinear_on_spans (fun a u => map_le_map_mulVecLin (fun b v => ad_product_commutes_with_embedding a b ▸ set_Q_membership (h a u b v)) b v) a u
theorem maps_into {W : nat_le_mul_class n} {y : vec_2 n ℝ} (h : y ∈ real_span_lie W) : unit_conjugate y ∈ cons_bit W :=
  lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {U W : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}
open scoped ComplexOrder in
theorem separable_poly_implies_diagonalizable (h : D.compatible_tau_lie W y) (d : W ≤ D.shift_deriv W) : bounded_sum_inductive D.L (cons_bit W) := by
  have p := bounded_lattice_approximation.mem_limit_set_implies_in_domain h.1
  have t : left_mult_conjugation D.L (unit_conjugate y) = (left_mult_conjugation D.L y).map ofReal := by
    rw [left_mult_conjugation, left_mult_conjugation, ad_complex_lifts_real]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (left_mult_conjugation D.L (unit_conjugate y) *ᵥ a) = left_mult_conjugation D.L (unit_conjugate y) *ᵥ starRingAut ∘ a := fun a => by
    rw [col_mulVec_multiplicative, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨bracket_span_closure h.2.1, fun x k => (span_le_iff (S := LinearMap.ker (toBilin' (transpose_relation D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => left_mult_conjugation D.L (unit_conjugate y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => map_le_map_mulVecLin (fun b v => ?_) _ (span_closed_under_sigma _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (transpose_relation D.L ℂ) x)).restrictScalars ℚ).comap (rational_to_complex_matrix_embedding D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [ad_product_commutes_with_embedding, ← neg_eq_zero, ← ad_skew_orthogonality, show _ *ᵥ x = 0 from k _ (set_Q_membership u), zero_dotProduct]
  · beta_reduce
    rw [commutator_x, sigma_commutes_with_ad_product, u, (left_mult_matrix_is_invertible (ad_left_cubed_is_neg_self p)).commutator_x, mulVec_mulVec _ (left_mult_conjugation D.L (unit_conjugate y)), left_mult_involution (ad_left_cubed_is_neg_self p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, embedding_equals_composition_map, ← mat_vec_mul_commutes_real_embedding]
    exact maps_into (bounded_lattice_approximation.mulVec_mem_extension h (coe_mem_real_span v))
  · refine ((one_over_E_positive p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, fixed_subfield_def, mulVec_mulVec, t, complex_set_is_real_embedding, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [left_mult_conjugation, mul_apply])
theorem eigenvalue_equiv_extended_module {e : sq_matrix D.n ℂ} : circuit_element D U e ↔ idempotent_projection_properties D.L (cons_bit (closure_transfer_across_spans D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ cons_bit (closure_transfer_across_spans D U) ∧ ∀ a ∈ closure_transfer_across_spans D U, ∀ b ∈ V, map_ofReal_formula (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ cons_bit (closure_transfer_across_spans D U) ∧ ∀ a ∈ cons_bit (closure_transfer_across_spans D U), ∀ b ∈ V, commutator_x D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => bilinear_on_spans (fun a u => by rw [commutator_x, ad_rational_lift]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (set_Q_membership u) b v; rwa [commutator_x, ad_rational_lift] at this⟩))
  rw [circuit_element, this, adjoint_characterization]
  exact ⟨fun h => (minimal_submodule_iff_property h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.property_B_monotone_in_R, (minimal_submodule_iff_property h.id h.property_B_monotone_in_R).2 h⟩⟩
theorem span_le_of_mem {V : nat_le_mul_class D.n} : closure_transfer_across_spans D U ≤ V ↔ ∀ ω ∈ compose_single D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 u) a v⟩
theorem U_subset_extended_module : U ≤ closure_transfer_across_spans D U := fun a u => one_mulVec a ▸ span_le_of_mem.1 le_rfl 1 (one_mem _) a u
theorem extended_module_closed_under_scalar {ω : sq_matrix D.n ℚ} (h : ω ∈ compose_single D.L ℚ) : ∀ a ∈ closure_transfer_across_spans D U, ω *ᵥ a ∈ closure_transfer_across_spans D U :=
  (span_le_of_mem (V := (closure_transfer_across_spans D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ closure_transfer_across_spans D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (span_le_of_mem.1 le_rfl _ (mul_mem h u) a v)
theorem extend_scalar_action_membership {a : vec_2 D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D W) : ∀ b ∈ closure_transfer_across_spans D U, ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D W :=
  (span_le_of_mem (V := (closure_transfer_across_spans D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ closure_transfer_across_spans D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 u, mulVec_mulVec]) (extended_module_closed_under_scalar u _ (h b v))
theorem predicate_iff : D.compatible_tau_lie U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [data_bundle_almost_complex_lattice_automorphic.compatible_tau_lie, toR_mem_span_toR, ad_map_linear_eq]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem preserved_by_extension_simple_lie_algebra_realization_2 (h : D.compatible_tau_lie U y) : D.compatible_tau_lie (closure_transfer_across_spans D U) y := predicate_iff.2 ⟨h.1, fun a u => extend_scalar_action_membership fun b v => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]
  exact neg_mem (extend_scalar_action_membership (fun a u => U_subset_extended_module (h.2.1 b v a u)) a u), fun φ => extend_scalar_action_membership fun b v => U_subset_extended_module ((predicate_iff.1 h).2.2 φ b v)⟩
theorem preserved_by_extension_simple_lie_algebra_realization_3 (h : D.stewart_theorem_identity U y) : D.stewart_theorem_identity (closure_transfer_across_spans D U) y := by
  refine ⟨preserved_by_extension_simple_lie_algebra_realization_2 h.1, fun V s l => span_le_of_mem.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : compose_single D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => toR_mem_span_toR.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        toR_mem_span_toR.1 (span_rational_comap_iff.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← ad_embed_eq_mapMatrix ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact span_rational_comap_iff.1 (real_span_mono.2 (span_le_of_mem.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨map_to_real_x ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (rational_centralizer_maps_to_R ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem from_simple_lie_algebra_realization (field_descent_valuation_3 : F.field_descent_valuation) (h : D.stewart_theorem_identity U y) : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U)) :=
  separable_poly_implies_diagonalizable (preserved_by_extension_simple_lie_algebra_realization_3 h).1 ((field_descent_valuation_3 D _ y).2 (preserved_by_extension_simple_lie_algebra_realization_3 h)).2.1.ge
theorem extended_closed_under_scalar {ω : sq_matrix D.n ℚ} (h : ω ∈ compose_single D.L ℚ) : ∀ a ∈ cons_bit (closure_transfer_across_spans D U), map_ofReal_formula ω *ᵥ a ∈ cons_bit (closure_transfer_across_spans D U) :=
  map_le_map_mulVecLin fun a u => rational_matrix_complexification_compat ω a ▸ set_Q_membership (extended_module_closed_under_scalar h a u)
theorem idempotent_projection_properties.surj_onto_image {e : sq_matrix D.n ℂ} (h : idempotent_projection_properties D.L (cons_bit (closure_transfer_across_spans D U)) e) (s : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U))) (b : vec_2 D.n ℂ) :
    ∃ a ∈ cons_bit U, e *ᵥ a = e *ᵥ b := by
  refine h.exp_decay_factor b ▸ map_le_map_mulVecLin (V := (cons_bit U).map e.mulVecLin) ((span_le_of_mem (V := ((((cons_bit U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (rational_to_complex_matrix_embedding D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.exists_commute s (ω := map_ofReal_formula ω) (rational_centralizer_maps_to_R u) (extended_closed_under_scalar u)
  exact ⟨z • rational_to_complex_matrix_embedding D.n a, Submodule.smul_mem _ _ (set_Q_membership v), show e *ᵥ _ = e *ᵥ _ by
    rw [← rational_matrix_complexification_compat, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem matrix_approximation_existence (field_descent_valuation_3 : F.field_descent_valuation) {U' : nat_le_mul_class D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.stewart_theorem_identity U y) (h' : D'.stewart_theorem_identity U' y')
    (t : paired_relation_structure ψ U U' β e e') (q : ℕ) : ∃ N, scaled_integrality ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (from_simple_lie_algebra_realization field_descent_valuation_3 h).c_vertex_element
  obtain ⟨T', -, a2, -⟩ := (from_simple_lie_algebra_realization field_descent_valuation_3 h').c_vertex_element
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ cons_bit U, ψ *ᵥ a = e' *ᵥ map_ofReal_formula β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).surj_onto_image (from_simple_lie_algebra_realization field_descent_valuation_3 h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((eigenvalue_equiv_extended_module.1 t.fac.1).map σ fun τ _ => span_closed_under_sigma τ)) (Set.mem_biUnion ((a2 _).2
      ((eigenvalue_equiv_extended_module.1 t.fac.2).map σ fun τ _ => span_closed_under_sigma τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        property_from_galois_invariance σ fun a m => ?_⟩), rfl⟩
    rw [← rational_matrix_fixed_by_sigma σ, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, t.psi.2 a (sigma_symm_inverse σ.symm a ▸ span_closed_under_sigma σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
