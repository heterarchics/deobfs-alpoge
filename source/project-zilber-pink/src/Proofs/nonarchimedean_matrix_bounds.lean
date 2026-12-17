import Proofs.adjoint_trace_form
import Proofs.cayley_transform_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  le_add_dup : IsNonarchimedean ν
def p_adic_val (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def OpSubgroupStructure (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def lifting_condition_integrality_embedding_bounded (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def witt_congruence_pair (r : ℝ) (P Q : Submodule K (vec_2 n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ Q, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem sum_bounded_by {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.le_add_dup a b).trans (max_le p q)) (by simpa using h0) h
theorem OpSubgroupStructure.add {x y : ι → K} (a : OpSubgroupStructure v r x) (b : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x + y) := fun i => (v.le_add_dup _ _).trans (max_le (a i) (b i))
theorem lifting_condition_integrality_embedding_bounded.add {A B : Matrix ι κ K} (a : lifting_condition_integrality_embedding_bounded v r A) (b : lifting_condition_integrality_embedding_bounded v r B) : lifting_condition_integrality_embedding_bounded v r (A + B) := fun i => OpSubgroupStructure.add (a i) (b i)
theorem lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : lifting_condition_integrality_embedding_bounded v r A) (b : OpSubgroupStructure v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    OpSubgroupStructure v (r * s) (A *ᵥ x) := fun i => sum_bounded_by _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem lifting_condition_integrality_embedding_bounded.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : lifting_condition_integrality_embedding_bounded v r A) (b : lifting_condition_integrality_embedding_bounded v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    lifting_condition_integrality_embedding_bounded v (r * s) (A * B) := fun i j => a.fin_enum_to_poly_ring (x := fun k => B k j) (fun k => b k j) p q i
theorem identity_matrix_degree_zero : lifting_condition_integrality_embedding_bounded v 1 (1 : sq_matrix n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : vec_2 n K) (i : ℤ) : Submodule K (vec_2 n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : vec_2 n K) (i : ℤ) : Submodule K (vec_2 n K) := ⨆ j ≤ i, wt L h j
def bounded_representation_data (c : ℕ) (h : vec_2 n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def base_change_data (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (transpose_relation L K).det)
def exists_commute (K : Type) [Field K] : Set (sq_matrix n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def monotone_sub (S : Set (sq_matrix n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def of_lb_and (x : vec_2 n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | parabolic_automorphism_structure L g}, parabolic_automorphism_structure.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ monotone_sub (exists_commute L K)
def bounded_kernel_set (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | lifting_condition_integrality_embedding_bounded v 1 g ∧ lifting_condition_integrality_embedding_bounded v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact lifting_condition_integrality_embedding_bounded.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, identity_matrix_degree_zero, fun i j => by simp⟩
def peirce_condition (h : vec_2 n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | lifting_condition_integrality_embedding_bounded v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := b.2 i x m s p q
    obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := a.2 i y one_le_y_x s p y2
    refine ⟨z, integer_matrix_one, total_scale, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact OpSubgroupStructure.add (one_mul (|r| * s) ▸ a.1.fin_enum_to_poly_ring h_zero_set_cover one_pos.le (by positivity)) power_p_minus_one_in_closure⟩⟩,
  identity_matrix_degree_zero, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def shift_le_out (b : ℝ) (g : GL (Fin n) K) : Prop := lifting_condition_integrality_embedding_bounded v b g.1 ∧ lifting_condition_integrality_embedding_bounded v b g⁻¹.1
variable [CharZero K]
def root_system_parameters (y : vec_2 n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def unipotent_radical_subgroup (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, root_system_parameters L y g}
def submodule_extension_structure (c : ℕ) (V : Submodule K (vec_2 n K)) (h : vec_2 n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), OpSubgroupStructure v r y ∧ root_system_parameters L y g
structure weight_decomposition_data (c : ℕ) (e : sq_matrix n K) (h x E F : vec_2 n K) (B : Prop) : Prop where
  auxiliary_implication_spectral_bounds_and_nilpotency : e * e = e ∧ eᵀ * transpose_relation L K = transpose_relation L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  level_c_preservation : bounded_representation_data L c h ∧ bounded_representation_data L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  scale_factor : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def T_valuation_property_template (P : ℕ → ℕ → ∀ {n : ℕ} (_ : structure_alt_jac n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), base_change_data L v c b → P c C L v b
def axiom_set_for_main_theorem : Prop := T_valuation_property_template fun c C n L K _ _ v b => ∀ h, bounded_representation_data L c h → OpSubgroupStructure v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  lifting_condition_integrality_embedding_bounded v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : vec_2 n K))
def unipotent_surjection_statement : Prop := T_valuation_property_template fun _ C n L K _ _ v b => unipotent_radical_subgroup L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), root_system_parameters L y g → parabolic_automorphism_structure L k.1 → root_system_parameters L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, root_system_parameters L y g ∧ root_system_parameters L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → OpSubgroupStructure v r y → lifting_condition_integrality_embedding_bounded v (b ^ C * r) (g.1 - 1)
def filtered_lifting_statement : Prop := T_valuation_property_template fun c C _ L K _ _ v b => ∀ V h r, bounded_representation_data L c h → OpSubgroupStructure v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), OpSubgroupStructure v r m → ∃ u, submodule_extension_structure L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, submodule_extension_structure L v c V h r u → u ∈ unipotent_radical_subgroup L K ∧ lifting_condition_integrality_embedding_bounded v (b ^ C * r) (u.1 - 1) ∧ submodule_extension_structure L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', submodule_extension_structure L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def lie_ideal_chart_cover_axioms_bundle : Prop := T_valuation_property_template fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (vec_2 n K)) (I : Set ℤ), bounded_representation_data L c h → OpSubgroupStructure v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    witt_congruence_pair v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, submodule_extension_structure L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def frobenius_lift_theta_axioms_bundle : Prop := T_valuation_property_template fun c C _ L K _ _ v b => ∀ V h h' r s, bounded_representation_data L c h → OpSubgroupStructure v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → bounded_representation_data L c h' → h' ∈ V → OpSubgroupStructure v s (h' - h) → b ^ C * r < 1 →
    (∀ i, witt_congruence_pair v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', submodule_extension_structure L v c V h (b ^ C * r) u ∧ submodule_extension_structure L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', submodule_extension_structure L v c V h r u → submodule_extension_structure L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, witt_congruence_pair v (b ^ C * r) (lo L h' i) (lo L h i) ∧ witt_congruence_pair v (b ^ C * r) (lo L h i) (lo L h' i)
def commuting_set_cardinality_bound : Prop := ∀ n (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K] c (S : Set (vec_2 n K)), (transpose_relation L K).det ≠ 0 →
  (∀ a ∈ S, bounded_representation_data L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def finite_covering_gl_condition_weight_decomposition_proximity_2 : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], shift_le_out (p_adic_val l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ bounded_kernel_set L (p_adic_val l) (l ^ j)⁻¹
def relative_index_conjugation_identity_weight_decomposition_proximity_3 : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime]
abbrev degree_bound_transfer (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def base_case_prop (l : ℕ) [Fact l.Prime] : Subgroup (degree_bound_transfer n l) := bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖
structure bounded_valuation_data (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : degree_bound_transfer n l) where
  (e₁ e : sq_matrix n ℚ_[l])
  (h h' x E F : vec_2 n ℚ_[l])
  t₀ : degree_bound_transfer n l
  ok : base_change_data L (p_adic_val l) c (l ^ β) ∧ 0 < a
  ty : weight_decomposition_data L c e h x E F B ∧ bounded_representation_data L c h'
  extract_witness_from_existential_bounded_field_degree_framework : (∀ y ∈ [h, h', x], OpSubgroupStructure (p_adic_val l) (l ^ β) y) ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ β) e ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ β) e₁ ∧ shift_le_out (p_adic_val l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ exists_commute L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ of_lb_and h → k ∈ monotone_sub {δ.1}) ∧
    (k ∈ monotone_sub {δ.1} → k ∈ of_lb_and h ⊓ of_lb_and h') ∧ (B → k ∈ monotone_sub {w.1} ⊓ of_lb_and h → k ∈ monotone_sub {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l} (d : bounded_valuation_data L l c a β B δ w t)
def bounded_valuation_data.K' : Subgroup (degree_bound_transfer n l) := base_case_prop L l ⊓ peirce_condition L (p_adic_val l) d.h' (l ^ a)⁻¹
def bounded_valuation_data.P (C : ℕ) : Subgroup (degree_bound_transfer n l) := bounded_kernel_set L (p_adic_val l) (l ^ (C * β))⁻¹ ⊓ monotone_sub {d.e, w.1} ⊓ of_lb_and (d.x - d.e *ᵥ d.x) ⊓
  peirce_condition L (p_adic_val l) d.h (l ^ (a + C * β))⁻¹ ⊓ peirce_condition L (p_adic_val l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure covering_condition_weight_decomposition_proximity (K' P : Subgroup (degree_bound_transfer n l)) (δ w t : degree_bound_transfer n l) (e : sq_matrix n ℚ_[l]) (m I J : ℕ) : Prop where
  tag_of : K' ≤ base_case_prop L l ∧ P ≤ base_case_prop L l ∧ bounded_kernel_set L (p_adic_val l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ shift_le_out (p_adic_val l) (l ^ m) t
  ad_orthogonality : ∃ 𝒱 : Finset (degree_bound_transfer n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ base_case_prop L l ⊓ monotone_sub {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ unipotent_radical_subgroup L ℚ_[l], z⁻¹ * g * k * t ∈ base_case_prop L l
  sp : ∃ 𝒮 : Finset (degree_bound_transfer n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ unipotent_radical_subgroup L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l → k = k'
end
def parametric_scheme (P : ℕ → ℕ → ∀ {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l},
    bounded_valuation_data L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : bounded_valuation_data L l c a β B δ w t), P C C' d
def step_5_property : Prop := parametric_scheme fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ base_case_prop L l ⊓ monotone_sub {δ.1, w.1}, ∃ u,
  submodule_extension_structure L (p_adic_val l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def separation_bound : Prop := parametric_scheme fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, covering_condition_weight_decomposition_proximity L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def inversion_conjugacy : Prop := parametric_scheme fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ unipotent_radical_subgroup L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def congruence_under_P : Prop := parametric_scheme fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ base_case_prop L l → shift_le_out (p_adic_val l) (l ^ (C' * β)) (t⁻¹ * k * t)
def galois_orbit_coverage : Prop := parametric_scheme fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  submodule_extension_structure L (p_adic_val l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1} ⊓ MulAction.stabilizer (degree_bound_transfer n l) (↑(u * t) : degree_bound_transfer n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (base_case_prop L l).relIndex S ∧ ∀ s ∈ S, shift_le_out (p_adic_val l) (l ^ (C' * β)) (t⁻¹ * s * t)
def existence_of_ideals_IJ : Prop := parametric_scheme fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, covering_condition_weight_decomposition_proximity L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def base_case_congruence_lift : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (δ w t : degree_bound_transfer n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1} →
  shift_le_out (p_adic_val l) (l ^ m) t → (l = 3 → 0 < m) → covering_condition_weight_decomposition_proximity L (base_case_prop L l) (bounded_kernel_set L (p_adic_val l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def step_2_commutator_property : Prop := parametric_scheme fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    shift_le_out (p_adic_val l) (l ^ (4 * a + C' * β)) g ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, OpSubgroupStructure (p_adic_val l) 1 y →
      ∃ y' ∈ lo L d.h' 0, OpSubgroupStructure (p_adic_val l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → OpSubgroupStructure (p_adic_val l) 1 ((k * t)⁻¹.1 *ᵥ y) → OpSubgroupStructure (p_adic_val l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end almost_complex_lattice_automorphic.weight_decomposition_proximity
