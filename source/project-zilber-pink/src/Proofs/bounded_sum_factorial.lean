import Proofs.vojta_triple_product
import Proofs.lie_weight_decomposition
import Proofs.weight_induction_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open frobenius_lift_framework (graded_structure)

inductive bounded_sum_inductive {V : Type} [AddCommGroup V] (M : Set V) : ℕ → V → Prop
  | zero (k) : bounded_sum_inductive M k 0
  | add {k x y} : x ∈ M ∨ -x ∈ M → bounded_sum_inductive M k y → bounded_sum_inductive M (k + 1) (x + y)
section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {M : Set V} {M' : Set V'} {k k' : ℕ} {x y : V}
theorem bounded_sum_inductive.le (a : bounded_sum_inductive M k x) : ∀ {k'}, k ≤ k' → bounded_sum_inductive M k' x := by
  induction a with
  | zero => exact fun _ => .zero _
  | add u _ ih => exact fun {k'} e => Nat.sub_add_cancel (le_of_add_le_right e) ▸ .add u (ih (by omega))
theorem bounded_sum_inductive.one_2 (u : x ∈ M) : bounded_sum_inductive M 1 x := add_zero x ▸ .add (.inl u) (.zero 0)
theorem bounded_sum_inductive.pair_compat (a : bounded_sum_inductive M k x) (b : bounded_sum_inductive M k' y) : bounded_sum_inductive M (k' + k) (x + y) := by
  induction a with
  | zero => exact (zero_add y).symm ▸ b.le le_self_add
  | add u _ ih => exact (add_assoc _ _ y).symm ▸ .add u ih
theorem bounded_sum_inductive.neg_2 (a : bounded_sum_inductive M k x) : bounded_sum_inductive M k (-x) := by
  induction a with
  | zero => exact (neg_zero : -(0 : V) = 0).symm ▸ .zero _
  | add u _ ih => rw [neg_add]; exact .add (by simpa using u.symm) ih
theorem bounded_sum_inductive.map (T : V →+ V') (t : ∀ x ∈ M, bounded_sum_inductive M' k' (T x)) (a : bounded_sum_inductive M k x) : bounded_sum_inductive M' (k * k') (T x) := by
  induction a with
  | zero => exact (map_zero T).symm ▸ .zero _
  | add u _ ih => rw [map_add, add_one_mul]; exact (u.elim (t _) fun v => by simpa using (t _ v).neg_2).pair_compat ih
theorem bounded_sum_inductive.span_inclusion (u : x ∈ M) (z : ℤ) : bounded_sum_inductive M z.natAbs (z • x) := by
  have : ∀ n : ℕ, bounded_sum_inductive M n (n • x) := fun n => n.rec ((zero_smul ℕ x).symm ▸ .zero _) fun n ih => succ_nsmul' x n ▸ .add (.inl u) ih
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  exacts [by simpa using this n, by simpa using (this n).neg_2]
theorem bounded_sum_inductive.int {c : ℂ} (a : bounded_sum_inductive {1} k c) : ∃ z : ℤ, z.natAbs ≤ k ∧ c = z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add u _ ih =>
    obtain ⟨z, p, rfl⟩ := ih
    exact u.elim (fun u => ⟨1 + z, by omega, by simp [show _ = (1 : ℂ) from u]⟩) fun u =>
      ⟨-1 + z, by omega, by simp [neg_eq_iff_eq_neg.1 (show _ = (1 : ℂ) from u)]⟩
end
variable {N l R j : ℕ} {H : graded_structure N l} {e f : Fin l → vec_2 N ℂ} {ε : ℤˣ} {x y : vec_2 N ℂ} {M : Set (vec_2 N ℂ)}
variable (H e) in
inductive monic_weighted_homogeneous_structure : ℕ → vec_2 N ℂ → Prop
  | one (k) : monic_weighted_homogeneous_structure 0 (e k)
  | commutator_x (k) {j x} : monic_weighted_homogeneous_structure j x → monic_weighted_homogeneous_structure (j + 1) (B H.L (e k) x)
variable (H) in
def SolutionBundle : Set (vec_2 N ℂ) := {h | ∃ ν, (∀ k, (ν k).natAbs ≤ 2) ∧ derivation_basis_structure H ν h}
variable (H e) in
def compatible_embedding_structure : Set (vec_2 N ℂ) := SolutionBundle H ∪ {x | ∃ j, monic_weighted_homogeneous_structure H e j x}
variable (H ε e f) in
structure TransferData : Prop where
  σ : Std H
  he : ∀ k ν h, derivation_basis_structure H ν h → B H.L h (e k) = (ε * ν k : ℤ) • e k
  eval_shifted : ∀ i j, B H.L (f j) (e i) ∈ SolutionBundle H
  gen : ∀ a, 0 < ε * H.wt a ⬝ᵥ 1 → ∃ k, ∃ c : ℂ, c ≠ 0 ∧ (e k = c • prime_bound a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧
    B H.L (e k) (prime_bound j) = c • prime_bound a)
theorem commutator_bound_iterated {C} (t : ∀ k, ∀ y ∈ M, bounded_sum_inductive M C (B H.L (e k) y)) (m : monic_weighted_homogeneous_structure H e j x) : ∀ y ∈ M, bounded_sum_inductive M ((2 * C) ^ (j + 1)) (B H.L x y) := by
  induction m with
  | one k => exact fun y u => (t k y u).le (by rw [pow_one]; omega)
  | commutator_x k _ ih =>
    intro y u
    rw [← sub_eq_iff_eq_add.2 (b_jacobi_identity _ _ _), sub_eq_add_neg]
    exact (((ih y u).map (B H.L _).toAddMonoidHom (t k)).pair_compat ((t k y u).map (B H.L _).toAddMonoidHom ih).neg_2).le (le_of_eq (by ring))
namespace TransferData
variable (g : TransferData H e f ε)
include g
theorem wt (m : monic_weighted_homogeneous_structure H e j x) {ν h} (c : derivation_basis_structure H ν h) : ∃ z : ℤ, B H.L h x = (ε * z : ℤ) • x ∧ (ν = 1 → z = j + 1) ∧
    ((∀ k, (ν k).natAbs ≤ 2) → z.natAbs ≤ 2 * (j + 1)) := by
  induction m with
  | one k => exact ⟨_, g.he k ν h c, fun u => by simp [u], fun u => u k⟩
  | commutator_x k _ ih =>
    obtain ⟨z, a, b, d⟩ := ih
    exact ⟨ν k + z, by rw [b_jacobi_identity, g.he k ν h c, a, map_zsmul, map_zsmul, LinearMap.smul_apply, mul_add, add_smul],
      fun u => by rw [b u, u]; push_cast; exact add_comm _ _, fun u => by have := u k; have := d u; omega⟩
theorem ht (m : monic_weighted_homogeneous_structure H e j x) {a} (z : x a ≠ 0) : H.wt a ⬝ᵥ 1 = ε * (j + 1) := by
  obtain ⟨h, c⟩ := weight_condition_existence g.σ 1
  obtain ⟨z', p, q, -⟩ := g.wt m c
  have := congrFun p a
  rw [bilinear_on_kernel c.1, c.2, q rfl, Pi.smul_apply, zsmul_eq_mul] at this
  exact Int.cast_injective (mul_right_cancel₀ z this)
theorem level_bound (m : monic_weighted_homogeneous_structure H e j x) : x = 0 ∨ j + 1 < N := or_iff_not_imp_left.2 fun z => by
  obtain ⟨a, u⟩ := Function.ne_iff.1 z
  have := (weight_entry_bound g.σ a).1
  rw [g.ht m u, Int.natAbs_mul, Int.units_natAbs] at this
  omega
theorem up (k) : ∀ y ∈ compatible_embedding_structure H e, bounded_sum_inductive (compatible_embedding_structure H e) 2 (B H.L (e k) y) := by
  rintro y (⟨ν, a, c⟩ | ⟨j, m⟩)
  · rw [b_antisymmetric, g.he k ν y c]
    exact (bounded_sum_inductive.span_inclusion (.inr ⟨_, .one k⟩) _).neg_2.le (by simpa [Int.natAbs_mul] using a k)
  · exact (bounded_sum_inductive.one_2 (.inr ⟨_, .commutator_x k m⟩)).le one_le_two
theorem matrix_to_complex (m : monic_weighted_homogeneous_structure H e j x) (u : y ∈ SolutionBundle H) : bounded_sum_inductive (compatible_embedding_structure H e) (2 * (j + 1)) (B H.L y x) := by
  obtain ⟨ν, a, c⟩ := u
  obtain ⟨z, p, -, q⟩ := g.wt m c
  exact p ▸ (bounded_sum_inductive.span_inclusion (.inr ⟨_, m⟩) _).le (by simpa [Int.natAbs_mul] using q a)
theorem bounded_of_succ (k) (m : monic_weighted_homogeneous_structure H e j x) : bounded_sum_inductive (compatible_embedding_structure H e) (4 ^ j) (B H.L (f k) x) := by
  induction m with
  | one i => exact .one_2 (.inl (g.eval_shifted i k))
  | @commutator_x i j _ m ih =>
    have := Nat.lt_pow_self (n := j) (by omega : 1 < 4)
    exact b_jacobi_identity (f k) _ _ ▸ ((g.matrix_to_complex m (g.eval_shifted i k)).pair_compat (ih.map (B H.L _).toAddMonoidHom (g.up i))).le (by omega)
theorem row_update_single (n : ℕ) : ∀ a, ε * H.wt a ⬝ᵥ 1 = n + 1 → ∃ c : ℂ, c ≠ 0 ∧ monic_weighted_homogeneous_structure H e n (c • prime_bound a) := by
  induction n with
  | zero =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, q, r, -⟩⟩ := g.gen a (by omega)
    exacts [⟨c, p, q ▸ .one k⟩, (mul_ne_zero ε.ne_zero (differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) g.σ j q trivial) (by omega)).elim]
  | succ n ih =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, -, r, q⟩⟩ := g.gen a (by omega)
    · rw [g.ht (.one k) (a := a) (by simpa [q] using p), ← mul_assoc, ← Units.val_mul, Int.units_mul_self] at u
      simp at u; omega
    · obtain ⟨d, s, t⟩ := ih j (by omega)
      exact ⟨d * c, mul_ne_zero s p, by simpa only [map_smul, q, smul_smul] using t.commutator_x k⟩
theorem graph_is_open {ε'} (g' : TransferData H f e ε') (hM : M = compatible_embedding_structure H e ∪ compatible_embedding_structure H f) (m : monic_weighted_homogeneous_structure H e j x) : ∀ y ∈ M, bounded_sum_inductive M ((2 * 4 ^ N) ^ N) (B H.L x y) := by
  have s : ∀ {M' k x}, M' ⊆ M → bounded_sum_inductive M' k x → bounded_sum_inductive M k x := fun a b => (b.map (.id _) fun x u => .one_2 (a u)).le (Nat.mul_one _).le
  rcases g.level_bound m with rfl | p
  · exact fun y _ => by simpa using bounded_sum_inductive.zero _
  have q := Nat.lt_pow_self (n := N) (by omega : 1 < 4)
  refine fun y u => (commutator_bound_iterated (C := 4 ^ N) (fun k y u => ?_) m y u).le (Nat.pow_le_pow_right (by omega) p.le)
  rcases hM ▸ u with u | u | ⟨i, u⟩
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y u)).le (by omega)
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y (.inl u))).le (by omega)
  · rcases g'.level_bound u with rfl | r
    exacts [by simpa using bounded_sum_inductive.zero _, (s (hM ▸ Set.subset_union_right) (g'.bounded_of_succ k u)).le (Nat.pow_le_pow_right (by omega) (by omega))]
end TransferData
theorem bilinear_form_coefficient {i j} (a) : B H.L (prime_bound i) (prime_bound j) a = H.L.c i a j := by simp [b_eq_ad_mul_vec, ad_single_basis_image]
theorem scalar_decomposition_weight_step {i i' m ν a} (c : weight_pair_condition H i i' m ν) (p : 0 < H.wt a ⬝ᵥ ν) {d : ℂ} (d0 : d ≠ 0) (u : ε * H.wt i ⬝ᵥ 1 = 1) : ∃ c : ℂ, c ≠ 0 ∧
    (d • prime_bound i = c • prime_bound a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧ B H.L (d • prime_bound i) (prime_bound j) = c • prime_bound a) := by
  obtain ⟨j, q⟩ := differential_order.teichmuller_downward c p
  have w := H.to_onnf_abbrev _ _ _ q
  by_cases z : H.wt j = 0
  · exact ⟨d, d0, .inl (by rw [H.one i a (by rw [w, z, add_zero]) c.hi_expand])⟩
  refine ⟨d * H.L.c i a j, mul_ne_zero d0 (Int.cast_ne_zero.2 q), .inr ⟨j, z, by rw [w, add_dotProduct, mul_add, u, add_comm], funext fun t => ?_⟩⟩
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, bilinear_form_coefficient]
  by_cases v : t = a
  · simp [v]
  · simp [v, not_not.1 fun r : H.L.c i t j ≠ 0 => v (H.one a t (w.trans (H.to_onnf_abbrev _ _ _ r).symm) (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero p.ne')).symm]
theorem def_dense_subspace_set (σ : Std H) {b : Fin l → Fin N} (hb : ∀ k, H.wt (b k) = Pi.single k 1) : ∃ f, TransferData H (prime_bound ∘ b) f 1 ∧ TransferData H f (prime_bound ∘ b) (-1) := by
  choose o m V c using fun k => σ.sub_module_action_property (i := b k) (by simp [hb])
  have m0 : ∀ k, ((m k : ℂ) / 2)⁻¹ ≠ 0 := fun k => inv_ne_zero (div_ne_zero (Int.cast_ne_zero.2 (c k).ne) two_ne_zero)
  have star_pair_index : ∀ y ∈ SolutionBundle H, -y ∈ SolutionBundle H := fun y ⟨ν, a, u⟩ =>
    ⟨-ν, by simpa using a, neg_mem u.1, fun i => by rw [map_neg, u.2, dotProduct_neg, Int.cast_neg]⟩
  have eval_shifted : ∀ i j, B H.L (prime_bound (b j)) (((m i : ℂ) / 2)⁻¹ • prime_bound (o i)) ∈ SolutionBundle H := fun i j => by
    rw [map_smul]
    by_cases u : j = i
    · obtain ⟨h, v⟩ := weight_condition_existence σ (V i)
      rw [u, bilinear_form_on_weight_vectors_formula σ (c i) v, inv_smul_smul₀ (mt inv_eq_zero.2 (m0 i))]
      exact ⟨_, fun k => by have := (c i).extract_witness_from_existential_bounded_field_degree_framework (b k); rw [hb, single_one_dotProduct] at this; omega, v⟩
    rw [show B H.L (prime_bound (b j)) (prime_bound (o i)) = 0 from funext fun a => (bilinear_form_coefficient a).trans (Int.cast_eq_zero.2 (by_contra fun r => by
      have w := H.to_onnf_abbrev _ _ _ r
      rw [(c i).neg_2, hb, hb] at w
      rcases σ.base.2 a with t | t
      exacts [by simpa [w, u, Ne.symm u] using t i, by simpa [w, u, Ne.symm u] using t j])), smul_zero]
    exact ⟨0, by simp, zero_mem _, by simp⟩
  have combine_tori : ∀ a, 0 < H.wt a ⬝ᵥ 1 → ∃ k, 0 < H.wt a ⬝ᵥ V k := fun a p => by
    by_contra! q
    obtain ⟨_, _, ν, d⟩ := σ.sub_module_action_property (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero p.ne')
    have z := (σ.base.2 a).resolve_right fun t => p.not_ge (Finset.sum_nonpos fun k _ => by simpa using t k)
    refine (d.two ▸ two_pos : 0 < H.wt a ⬝ᵥ ν).not_ge (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (z k) ?_)
    have f1 := d.root_string_dot_product_identity (V k)
    have f2 := (c k).root_string_dot_product_identity ν
    rw [hb, single_one_dotProduct, Finset.sum_congr rfl fun a _ => mul_comm _ _, f1] at f2
    exact nonpos_of_mul_nonpos_right (f2 ▸ mul_nonpos_of_nonneg_of_nonpos d.to_nat_primrec.le (q k)) (c k).to_nat_primrec
  refine ⟨fun k => ((m k : ℂ) / 2)⁻¹ • prime_bound (o k), ⟨σ, fun k ν h u => by simp [bilinear_on_weight_vector u.1, u.2, hb, Int.cast_smul_eq_zsmul],
    fun i j => b_antisymmetric _ _ ▸ star_pair_index _ (eval_shifted j i), fun a p => (combine_tori a (by simpa using p)).imp fun k q => by
      simpa only [one_smul, Function.comp_apply] using scalar_decomposition_weight_step (ε := 1) (c k) q one_ne_zero (by simp [hb])⟩, ⟨σ, fun k ν h u => by
        rw [map_smul, bilinear_on_weight_vector u.1, u.2, (c k).neg_2, hb, smul_comm, Int.cast_smul_eq_zsmul]; simp, eval_shifted, fun a p => ?_⟩⟩
  obtain ⟨a', u⟩ := differential_order.weight_inverse_exists σ a
  exact (combine_tori a' (by simpa [differential_order.weight_dot_product_negation u] using p)).imp fun k q => scalar_decomposition_weight_step (c k).symm (by rwa [dotProduct_neg, ← differential_order.weight_dot_product_negation u]) (m0 k) (by
    simp [(c k).neg_2, hb])
theorem independent_evaluations_bound (σ : Std H) : ∃ (x : Fin N → vec_2 N ℂ) (ψ : Fin N → vec_2 N ℂ →ₗ[ℂ] ℂ) (v : Fin N → ℤ) (u : Fin N → Fin N → Fin N → ℤ),
    (∀ a, x a ∈ vanishing_submodule_algebraic_group_decomposition H ℂ {H.wt a} ∧ v a ≠ 0 ∧ compatible_homomorphism_data ((2 * 4 ^ N) ^ N) 3 (v a) ∧ ∀ j, ψ a (x j) = if a = j then v a else 0) ∧
      ∀ i a j, compatible_homomorphism_data ((2 * 4 ^ N) ^ N) 3 (u i a j) ∧ ψ a (B H.L (x i) (x j)) = u i a j := by
  choose b hb using σ.base.1
  obtain ⟨f, g, g'⟩ := def_dense_subspace_set σ hb
  obtain ⟨M, hM⟩ : ∃ M, M = compatible_embedding_structure H (prime_bound ∘ b) ∪ compatible_embedding_structure H f := ⟨_, rfl⟩
  have K0 : 0 < (2 * 4 ^ N) ^ N := by positivity
  have monomial_to_poly : ∀ x ∈ M, x ∈ SolutionBundle H ∨ ∀ y ∈ M, bounded_sum_inductive M ((2 * 4 ^ N) ^ N) (B H.L x y) := fun x u => by
    rcases hM ▸ u with (u | ⟨i, u⟩) | u | ⟨i, u⟩
    exacts [.inl u, .inr (g.graph_is_open g' hM u), .inl u, .inr (g'.graph_is_open g (hM.trans (Set.union_comm _ _)) u)]
  generalize (2 * 4 ^ N) ^ N = K at *
  have op : ∀ y ∈ M, ∀ {k x}, bounded_sum_inductive M k x → bounded_sum_inductive M (k * K) (B H.L x y) := fun y v _ _ => bounded_sum_inductive.map ((B H.L).flip y).toAddMonoidHom fun x u =>
    (monomial_to_poly x u).elim (fun ⟨_, _, p⟩ => (monomial_to_poly y v).elim (fun ⟨_, _, q⟩ => (bilinear_form_vanishes_on_weight_set σ p.1 q.1).symm ▸ .zero _ : _ → bounded_sum_inductive M K (B H.L x y))
      fun q => b_antisymmetric x y ▸ (q x u).neg_2) (· y v)
  have it : ∀ κ {k y}, bounded_sum_inductive M k y → ∃ z : ℤ, z.natAbs ≤ k * K ∧ property_z_monotone_in_R H (b κ) y = z := fun κ k y a => by
    simpa [b_eq_ad_mul_vec, algebraMap_id] using ((op (prime_bound (b κ)) (hM ▸ .inl (.inr ⟨_, .one κ⟩)) a).map (Pi.evalAddMonoidHom _ (b κ)) (M' := {1}) (k' := 1)
      fun x u => by
        by_cases z : x (b κ) = 0
        · exact show bounded_sum_inductive _ _ (x (b κ)) by rw [z]; exact .zero _
        rcases hM ▸ u with (⟨_, _, u⟩ | ⟨i, u⟩) | ⟨_, _, u⟩ | ⟨i, u⟩
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g.ht u z
          cases u with
          | one k => exact .one_2 (by by_cases r : b κ = b k <;> simp_all)
          | commutator_x => simp [hb] at this; omega
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g'.ht u z
          simp [hb] at this; omega).int
  let q := Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans σ.rank)
  have : ∀ a, ∃ x ∈ M, (∀ z : H.wt a = 0, derivation_basis_structure H (Pi.single (q ⟨a, z⟩) 1) x) ∧ (H.wt a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ x = c • prime_bound a) := fun a => by
    by_cases z : H.wt a = 0
    · obtain ⟨h, c⟩ := weight_condition_existence σ (Pi.single (q ⟨a, z⟩) 1)
      exact ⟨h, hM ▸ .inl (.inl ⟨_, fun k => by rw [Pi.single_apply]; split_ifs <;> simp, c⟩), fun _ => c, fun u => (u z).elim⟩
    rcases (differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) σ a z trivial).lt_or_gt with p | p
    · obtain ⟨c, s, t⟩ := g'.row_update_single ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_neg, Units.val_one]; omega)
      exact ⟨_, hM ▸ .inr (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
    · obtain ⟨c, s, t⟩ := g.row_update_single ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_one]; omega)
      exact ⟨_, hM ▸ .inl (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
  choose x xM x0 x1 using this
  have xs : ∀ a, x a ∈ vanishing_submodule_algebraic_group_decomposition H ℂ {H.wt a} := fun a => (em (H.wt a = 0)).elim (fun z i r => (x0 a z).1 i (z ▸ r)) fun z =>
    let ⟨_, _, t⟩ := x1 a z; t ▸ Submodule.smul_mem _ _ (single_in_vanishing rfl)
  have a0 : ∀ i {w y}, y ∈ vanishing_submodule_algebraic_group_decomposition H ℂ {w} → w ≠ 0 → property_z_monotone_in_R H i y = 0 := fun i w y u z => ad_vanishing_in_weight_support u i i (by simpa using z.symm)
  have : ∀ a, ∃ ψ : vec_2 N ℂ →ₗ[ℂ] ℂ, ψ (x a) ≠ 0 ∧ (∀ j, a ≠ j → ψ (x j) = 0) ∧ ∀ y, bounded_sum_inductive M K y → ∃ z : ℤ, compatible_homomorphism_data K 3 z ∧ ψ y = z := fun a => by
    by_cases z : H.wt a = 0
    · refine ⟨property_z_monotone_in_R H (b (q ⟨a, z⟩)), by simp [(x0 a z).2, hb], fun j u => (em (H.wt j = 0)).elim (fun r => ?_) (a0 _ (xs j)), fun y u =>
        (it _ u).imp fun z r => ⟨r.1.trans ((sq K).ge.trans (Nat.pow_le_pow_right K0 (by omega))), r.2⟩⟩
      simp [(x0 j r).2, hb, u]
    obtain ⟨o, m, ν, c⟩ := σ.sub_module_action_property z
    obtain ⟨κ, r⟩ := Function.ne_iff.1 (show ν ≠ 0 from fun r => by simpa [r] using c.two)
    refine ⟨property_z_monotone_in_R H (b κ) ∘ₗ (B H.L).flip (x o), ?_, fun j u => a0 _ (mulVec_composite_vanishing (S'' := {H.wt j + H.wt o}) (ad_vanishing_in_weight_support (xs j)) (xs o) (by
      rintro _ rfl _ rfl; rfl)) fun t => u (H.one _ _ (add_right_cancel (c.weight_inverse_exists.trans t.symm)) z), fun y u =>
        (it κ (op _ (xM o) u)).imp fun z r => ⟨r.1.trans (pow_three' K).ge, r.2⟩⟩
    obtain ⟨h, w⟩ := weight_condition_existence σ ν
    obtain ⟨c1, s1, t1⟩ := x1 a z
    obtain ⟨c2, s2, t2⟩ := x1 o c.weight_at_j_nonzero
    simpa [t1, t2, bilinear_form_on_weight_vectors_formula σ c w, w.2, hb, s1, s2, c.ne] using r
  choose ψ p1 p2 two_pow_le_ack_three using this
  choose v v1 v2 using fun a => two_pow_le_ack_three a _ ((bounded_sum_inductive.one_2 (xM a)).le K0)
  choose u u1 using fun i a j => two_pow_le_ack_three a _ (one_mul K ▸ op _ (xM j) (.one_2 (xM i)))
  refine ⟨x, ψ, v, u, fun a => ⟨xs a, fun z => p1 a (by simp [v2, z]), v1 a, fun j => ?_⟩, u1⟩
  split_ifs with r
  exacts [r ▸ v2 a, (p2 a j r).trans Int.cast_zero.symm]
theorem is_evaluation_lift_propagation (σ : Std H) (s : N ≤ R) (h : 99 ≤ R) : ∃ H' : graded_structure N l, H'.wt = H.wt ∧ Std H' ∧ Sc (structure_equiv_lift R 4) H'.L ∧ ∃ β : sq_matrix N ℂ, IsUnit β ∧
    β ∈ approx_condition_A H ℂ {0} ∧ ∀ x, β * ad H'.L ℂ x = ad H.L ℂ (β *ᵥ x) * β := by
  obtain ⟨x, ψ, v, u, p, q⟩ := independent_evaluations_bound σ
  have zero_pos_def : ((∏ a, v a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (p a).2.1)
  obtain ⟨β, hβ⟩ : ∃ β : sq_matrix N ℂ, ∀ a, βᵀ a = ((∏ a, v a : ℤ) : ℂ) • x a := ⟨(of fun a => _)ᵀ, fun _ => rfl⟩
  have ev : ∀ a y, ψ a (β *ᵥ y) = (∏ a, v a : ℤ) * v a * y a := fun a y => by
    rw [← vecMul_transpose, vecMul_eq_sum]
    simp only [map_sum, map_smul, row, hβ, (p a).2.2.2, smul_eq_mul]
    simp [mul_comm]
  have v0 : ∀ a, ((∏ a, v a : ℤ) * v a : ℂ) ≠ 0 := fun a => mul_ne_zero zero_pos_def (Int.cast_ne_zero.2 (p a).2.1)
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun y z t => funext fun a => mul_left_cancel₀ (v0 a) (by rw [← ev, ← ev, t])
  have sh : β ∈ approx_condition_A H ℂ {0} := fun i j t => (congrFun (hβ j) i).trans (mul_eq_zero_of_right _ ((p j).1 i fun r => t (sub_eq_zero.2 r)))
  obtain ⟨L, e, hm⟩ := filtration_structure_module_map_teichmuller_2.M.exists_lifted_adjoint_from_column_data (L := H.L) un (c := fun i => of fun a j => u i a j * ∏ t ∈ Finset.univ.erase a, v t) fun i =>
    Matrix.ext fun a j => by
      obtain ⟨y, t⟩ := mulVec_surjective_iff_isUnit.2 un (B H.L (βᵀ i) (βᵀ j))
      refine Eq.trans (congrFun (congrArg β.mulVec (funext fun k => mul_left_cancel₀ (v0 k) ?_)) a) (congrFun t a)
      rw [← ev k y, t, hβ, hβ, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, (q i k j).2]
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eq_intCast, ← Finset.mul_prod_erase _ v (Finset.mem_univ k), smul_eq_mul, Int.cast_mul]
      ring
  obtain ⟨β', i_two_ge_one⟩ := un.exists_right_inv
  have E : ∀ i, (Int.castRingHom ℂ).mapMatrix (L.c i) = β' * (ad H.L ℂ (βᵀ i) * β) := fun i => by
    rw [← filtration_structure_module_map_teichmuller_2.M.ad_single_maps_to_int_matrix, show βᵀ i = β *ᵥ Pi.single i 1 from (mulVec_single_one β i).symm, ← hm, ← mul_assoc, mul_eq_one_comm.1 i_two_ge_one, one_mul]
  have xs : ∀ i, βᵀ i ∈ vanishing_submodule_algebraic_group_decomposition H ℂ {H.wt i} := fun i => hβ i ▸ Submodule.smul_mem _ _ (p i).1
  have upper_bound_x : β' ∈ approx_condition_A H ℂ {0} := fun i j t => differential_order.spanning_communicator_condition.action_preserves_membership (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i_two_ge_one i j (sub_ne_zero.1 t)
  refine ⟨⟨L, H.wt, fun i j k t => by_contra fun r => t (Int.cast_eq_zero.1 ((congrFun₂ (E i) k j).trans (weight_support_mul (S'' := {H.wt i}) upper_bound_x
    (weight_support_mul (S'' := {H.wt i}) (ad_vanishing_in_weight_support (xs i)) sh (by simp)) (by simp) k j fun o => r (sub_eq_iff_eq_add.1 o)))), H.one, fun i j t =>
      Submodule.mem_span_singleton.2 ⟨L.c i j j, funext fun a => ?_⟩⟩, rfl, ⟨fun z => ?_, fun i t => filtration_structure_module_map_teichmuller_2.M.inj_on_powers_of_nonroot ?_, σ.base, σ.rank⟩,
    ⟨s.trans (iterate_extensive h), fun i a j => ?_⟩, β, un, sh, hm⟩
  · have c : βᵀ i ∈ kernel_zero_submodule H := fun a r => xs i a (t ▸ r)
    have := congrFun₂ (E i) a j
    rw [ad_is_diagonal_on_kernel c, ← inner_product_identity.2 fun a b r => equal_weight_equal_entry σ c (sub_eq_zero.1 (not_not.1 (mt (sh a b) r))).symm, ← mul_assoc, mul_eq_one_comm.1 i_two_ge_one, one_mul] at this
    by_cases r : a = j
    · simp [r, filtration_structure_module_map_teichmuller_2.M.ad_single_maps_to_int_matrix]
    · simp [r, filtration_structure_module_map_teichmuller_2.M.ad_single_maps_to_int_matrix, show L.c i a j = 0 from Int.cast_eq_zero.1 (this.trans (diagonal_apply_ne _ r))]
  · have := congrArg det (filtration_structure_module_map_teichmuller_2.M.intertwining_implies_casimir_relation un hm)
    rw [det_mul, det_mul, det_transpose, show transpose_relation L ℂ = (Rat.castHom ℂ).mapMatrix (transpose_relation L ℚ) from Matrix.ext fun _ _ => by simp [transpose_relation],
      ← RingHom.map_det, show (transpose_relation L ℚ).det = 0 from z, map_zero] at this
    have d := ((isUnit_iff_isUnit_det _).1 un).ne_zero
    exact mul_ne_zero (mul_ne_zero d (determinant_nat_abs σ)) d this.symm
  · have c : βᵀ i = β i i • prime_bound i := funext fun a => (em (a = i)).elim (fun r => by simp [r]) fun r => by
      simpa [r] using xs i a fun o => r (H.one i a (Eq.symm o) t).symm
    have := (SemiconjBy.pow_right (hm (Pi.single i 1)) 3).eq
    rw [mulVec_single_one, show β.col i = _ from c, ad_smul_linear_bilinear_symplectic_bounds, smul_pow, (H_satisfies_conditions σ).1.uniform_ball i t, smul_zero, zero_mul, un.mul_right_eq_zero,
      filtration_structure_module_map_teichmuller_2.M.ad_single_maps_to_int_matrix] at this
    rw [map_pow, map_zero, ← this, filtration_structure_module_map_teichmuller_2.M.ad_single_maps_to_int_matrix]; rfl
  · have K : (2 * 4 ^ N) ^ N ≤ structure_equiv_lift R 2 ^ 2 := by
      rw [structure_equiv_lift, ← pow_mul]
      exact (Nat.pow_le_pow_left ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) N)).trans (pow_succ' R N).ge) N).trans
        ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have c : (Finset.univ.erase a).card ≤ R := (Finset.card_le_univ _).trans (by simpa using s)
    rw [Int.abs_eq_natAbs, Int.ofNat_le, show L.c i a j = _ from congrFun₂ (congrFun e i) a j]
    exact le_trans ((q i a j).1.mul (bounded_prod_factorial_bound_arithmetic_structure fun t => (p t).2.2.1)) ((Nat.pow_le_pow_left K _).trans ((pow_mul _ _ _).ge.trans
      (height_function_power_bound (e := 2) h (by nlinarith))))

end fast_growing_bounds_algebraic.algebraic_group_decomposition
