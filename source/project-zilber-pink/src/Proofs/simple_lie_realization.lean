import Proofs.lie_algebra_abelian_range

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Complex Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open LieAlgebra (IsSimple)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem bounded_integer_basis_from_rational (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem ext_galois_basis (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  bounded_integer_basis_from_rational ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem nonexpansive {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := exists_weight_data b
  obtain ⟨N, fin_sum_inclusion⟩ := exists_positive_definite_form (base_supp_surjective b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.height_sup_le_bounded_arithmetic_instances_3 e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (eval_in_V_pow (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := fin_sum_inclusion.is_root_implies_self_pairing_two (W.wt a m ▸ W.scaling_factor_existence j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have shift_two : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y shift_two fun t => (h t).2
  have q_bracket_bound := (p2 a n1).2 u
  have pm_identity := (p2 a' shift_two).1
  have ev_negation_identity := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have four_arg_typed_product := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at ev_negation_identity four_arg_typed_product
  omega
end

variable {n : ℕ} {L : structure_alt_jac n} {S T T₀ : Submodule ℂ (vec_2 n ℂ)} {e ε : sq_matrix n ℂ}
theorem bounded_sum_inductive.top (s : bounded_sum_inductive L S) : bounded_sum_inductive L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [fixed_subfield_def, ad_trace_bilinear_form, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem idempotent_projection_properties.p_adic_span_submodule (h : idempotent_projection_properties L S e) (s : bounded_sum_inductive L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] vec_2 n ℂ) (p : vec_2 n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = commutator_x L (j x) (j y) := by
  letI := left_right_mul L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (vec_2 n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.witt_ideal a (u ▸ h.le a) b v }
  obtain ⟨x, x1, c0_prime_bound⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => c0_prime_bound (h.bracket_orthogonal_fixed_implies_zero s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.exp_decay_factor,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, integer_matrix_one, total_scale⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.exp_decay_factor a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (commutator_x L _) w).trans (h.multiplicative_action_instance s (s.sub a u) t).symm⟩) z ⟨z, integer_matrix_one, rfl⟩ z.2 (fun d => total_scale (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def partition_data : Prop := (∀ t ∈ T, (∀ b ∈ S, commutator_x L t b ∈ S) ∧ ∀ t' ∈ T, commutator_x L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, commutator_x L t (commutator_x L t z) = 0) → z ∈ T
theorem idempotent_projection_properties.tor (h : idempotent_projection_properties L S e) (s : bounded_sum_inductive L S) (c : partition_data L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.special_perm_commutes_with_product s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, commutator_x, mulVec_zero]
theorem idempotent_projection_properties.ext_galois_basis (h : idempotent_projection_properties L S e) (s : bounded_sum_inductive L S) (c : partition_data L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] vec_2 n ℂ) (p : vec_2 n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, commutator_x L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = commutator_x L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := h.p_adic_span_submodule s
  have commutator_prop_imp : ∀ x, e *ᵥ j x = j x := fun x => by rw [← delta_eq_difference, delta_x_expansion_sum]
  have h_exponential_bound : ∀ a, (∀ b ∈ S, commutator_x L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = commutator_x L a (j y) := fun a u y => by rw [h_main_implication, delta_eq_difference, ← h.multiplicative_action_instance s u (commutator_prop_imp y)]
  have h_mul_le_14 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← delta_x_expansion_sum ⁅x, y⁆, h_main_implication, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.ext_galois_basis (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (h_mul_le_14 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => h_mul_le_14 x y u v) fun y k => c.2 _ (commutator_prop_imp y ▸ h.le _) fun t u => by
      rw [← h_exponential_bound t (c.1 t u).1, ← h_exponential_bound t (c.1 t u).1, k _ (show j (p t) ∈ T from delta_eq_difference t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, delta_x_expansion_sum, delta_eq_difference, commutator_prop_imp, fun _ => Iff.rfl, h_exponential_bound⟩
variable (L) in
abbrev embed_torsion (a : vec_2 n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev small_nats_distinct_mod_p_private := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem eigenvector_iff_ad_eq_scalar {a y : vec_2 n ℂ} {z : ℂ} : y ∈ embed_torsion L a z ↔ commutator_x L a y = z • y := Module.End.mem_eigenspace_iff

theorem main_structure_theorem_simple_lie_algebra_realization (ty : main_lie_classification_prop) (product_height : Lie.m_property) (s : bounded_sum_inductive L S) (h : idempotent_projection_properties L S e) (h₀ : idempotent_projection_properties L ⊤ ε) (exp_decay_factor : ε * e = e) (c : partition_data L ⊤ T) (c₀ : partition_data L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → vec_2 n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, commutator_x L (m σ) (commutator_x L (m σ) (commutator_x L (m σ) y)) = commutator_x L (m σ) y)
    (le_add_dup : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, commutator_x L a b ∈ S) → ∀ b, R (commutator_x L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (commutator_x L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → commutator_x L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ small_nats_distinct_mod_p_private L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ embed_torsion L s z) ∧
      ∃ z, b ∈ embed_torsion L s z) → a ∉ T → c = commutator_x L a b → c ∉ T → commutator_x L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, embed_torsion L ν i = ⊤ ∧
      finrank ℂ ↥(small_nats_distinct_mod_p_private L e ⊓ embed_torsion L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ embed_torsion L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, embed_torsion L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ small_nats_distinct_mod_p_private L e) ∨
        ((embed_torsion L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp, h_exponential_bound⟩ := h₀.ext_galois_basis s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := h.ext_galois_basis s c₀
  replace h_exponential_bound := fun a => h_exponential_bound a fun _ _ => trivial
  have left_cancel_J_mul_Jprime : Function.Injective j := Function.LeftInverse.injective delta_x_expansion_sum
  have ii : Function.Injective i := Function.LeftInverse.injective i_two_ge_one
  have h_mul_le_14 : ∀ x y, commutator_x L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, h_exponential_bound, commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie]
  have iterate_six_unfold : ∀ a, (∀ b ∈ S, commutator_x L a b ∈ S) → ∀ y, q (commutator_x L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [choice_cubic_bound a u, inv_gamma_mul_eq_one, inv_gamma_mul_eq_one, h.special_perm_commutes_with_product s u])
  have f_i_nonzero : ∀ z, j (p (i z)) = i z := fun z => by rw [delta_eq_difference, ← iterate_three_eq_compose, mulVec_mulVec, exp_decay_factor]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => left_cancel_J_mul_Jprime (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [f_i_nonzero, h_exponential_bound, f_i_nonzero, ← choice_cubic_bound _ (s.sub _ (iterate_three_eq_compose x ▸ h.le _)), i_two_ge_one])⟩, f_i_nonzero⟩
  have proper_subgroup_existence : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, local_chart_independence_structure f (p (m σ)) (⟨q (m σ), (iterate_four_eq_compose _).2 (inv_gamma_mul_eq_one _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    left_cancel_J_mul_Jprime (by rw [h_exponential_bound, f1, f1, choice_cubic_bound _ (c₀.1 _ (m1 σ).1).1])
  have wronskian_growth_bound : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    left_cancel_J_mul_Jprime (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [h_exponential_bound, (m1 σ).2])
  have matrix_right_inverse : small_nats_distinct_mod_p_private L e = (commute_int_cast_ad f).comap p := Submodule.ext fun y => by
    simp only [commute_int_cast_ad, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j left_cancel_J_mul_Jprime,
      ← h_mul_le_14, f1]
    exact ⟨fun k z => k _ ⟨_, iterate_three_eq_compose z⟩, fun k _ ⟨a, u⟩ => ((inv_gamma_mul_eq_one a).trans u) ▸ k (q a)⟩
  have matrix_left_inverse : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((inv_gamma_mul_eq_one a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (iterate_three_eq_compose z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have unit_shift_lemma : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((delta_x_expansion_sum a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, delta_x_expansion_sum, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have pair_four_eq_neg_2 : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ embed_torsion L (j x) z ∧
      embed_torsion L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ eigenvector_iff_ad_eq_scalar.2 (by rw [h_mul_le_14, delta_x_expansion_sum, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← eigenvector_iff_ad_eq_scalar.1 u, h_mul_le_14, delta_x_expansion_sum]; rfl)⟩
  have K_difference_in_span : ∀ x, ⨆ k : ℤ, embed_torsion L (j x) k = (Lie.span_implies x).comap p := fun x => le_antisymm
    (iSup_le fun k => (pair_four_eq_neg_2 x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.span_implies x), ← unit_shift_lemma, Lie.span_implies, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (pair_four_eq_neg_2 x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => eigenvector_iff_ad_eq_scalar.2 (by simp [h_mul_le_14, u])))
  have bounded_isotropic_set_cardinality : ∀ x, embed_torsion L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (pair_four_eq_neg_2 x 1).2 u, by rw [← one_smul ℂ y, ← eigenvector_iff_ad_eq_scalar.1 u, h_mul_le_14, delta_x_expansion_sum]⟩) (pair_four_eq_neg_2 x 1).1
  have ackermann_7_realization : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨delta_x_expansion_sum z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((delta_x_expansion_sum z).symm ▸ v.1), z, v.2, w⟩⟩
  have ackermann_8_realization : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j left_cancel_J_mul_Jprime A).finrank_eq.symm
  have ackermann_9_realization : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (commutator_prop_imp _).2 (delta_eq_difference t ▸ h₀.tor s.top c t u),
    (delta_eq_difference t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (commutator_prop_imp x).1 u, (h_main_implication x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ commute_int_cast_ad f := by
    by_contra! k
    obtain ⟨x, x1, c0_prime_bound⟩ := h.ex
    have := LinearMap.congr_fun (le_add_dup _ ((ad_linear_map_simultaneous_diagonalization_lie L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.exp_decay_factor a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (ad_antisymmetry_lie_algebra_adjoint_properties _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (commutator_x L _ _), mulVecLin_apply, h.special_perm_commutes_with_product s (c₀.1 _ (m1 σ).1).1, ← inv_gamma_mul_eq_one, ← f1, ← h_exponential_bound,
          LT.mem_iff_ad_zero.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact c0_prime_bound (h.bracket_orthogonal_fixed_implies_zero s x1 fun y _ => by rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have shift_two : ¬ Lie.Ab b'.A (fiber_image_set_finite_branch_covering (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, height_zero_real, r1, r2⟩ := simple_lie_algebra_represented product_height b' a
    refine height_zero_real (LinearMap.ext fun z => i_two_ge_one z ▸ LinearMap.congr_fun (le_add_dup t (ρ.comp q) (fun a => congrArg ρ (by rw [← inv_gamma_mul_eq_one, i_two_ge_one]))
      (fun a u y => (congrArg ρ (iterate_six_unfold a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') proper_subgroup_existence (wronskian_growth_bound σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).eval_shifted k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (iterate_six_unfold _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, sum_bounded_by_next_growth, _, ⟨σ, rfl⟩, ν, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties, roundtrip⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.mem_iff_ad_zero.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (commutator_prop_imp _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((iterate_four_eq_compose z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(commutator_prop_imp _).2 (delta_eq_difference _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), wronskian_growth_bound σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 shift_two
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, iterate_three_eq_compose z⟩, (iterate_four_eq_compose z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (commutator_prop_imp ν).1 opaque_implication_3, h_main_implication ν, ?_, ?_,
    roundtrip.imp (fun t => ⟨matrix_left_inverse.ge ⟨_, t.1, delta_eq_difference _⟩, ?_⟩) fun t => ⟨?_, ackermann_9_realization ▸ (ackermann_8_realization _).trans_le t.2⟩⟩
  · rw [matrix_right_inverse, matrix_left_inverse, unit_shift_lemma]
    exact sum_bounded_by_next_growth _ fun x u => left_cancel_J_mul_Jprime (by rw [← h_mul_le_14, f1, k _ ((iterate_four_eq_compose x).1 u) (iterate_three_eq_compose x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (delta_eq_difference a).trans u⟩
    rw [h_mul_le_14] at e'
    subst e'
    rw [h_mul_le_14, delta_x_expansion_sum, nonexpansive b t1 (fun t => (v _ ((commutator_prop_imp _).1 t.2)).imp (Exists.imp fun z k => delta_x_expansion_sum a ▸ Module.End.mem_eigenspace_iff.1
      ((pair_four_eq_neg_2 _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((pair_four_eq_neg_2 _ z).2 k))) (mt (commutator_prop_imp _).1 w) (mt (commutator_prop_imp _).1 w'),
      map_zero]
  · rw [K_difference_in_span, implies_four_properties, Submodule.comap_top]
  · rwa [← delta_eq_difference, bounded_isotropic_set_cardinality, matrix_right_inverse, matrix_left_inverse, ackermann_7_realization, ← Submodule.map_inf _ left_cancel_J_mul_Jprime, ackermann_8_realization, ackermann_8_realization]
  · rw [matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, ← t.2, ← K_difference_in_span]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [eigenvector_iff_ad_eq_scalar, eigenvector_iff_ad_eq_scalar, map_smul, commutator_x, commutator_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [matrix_left_inverse, ackermann_9_realization, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (pair_four_eq_neg_2 ν 0).2 u, (delta_eq_difference y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (pair_four_eq_neg_2 ν 0).1 ⟨y, u, rfl⟩, (h_main_implication y).trans v⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
