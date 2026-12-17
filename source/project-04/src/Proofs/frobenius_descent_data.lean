module
public import Proofs.artin_hasse_p_derivative

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

structure descent_data_descent_data_frobenius_lifting (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  residue_map_coe_eq_residue : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  adjoin_range_eq_top : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  jacobian_alg_hom : ι → Subalgebra B S
  invert_coordinate : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  system_term_in_valuation_ring : ∀ c, pole c ∈ invert_coordinate c
  pole_order : pole origin = 1
  red_in_teichmuller_prod : ∀ c, ∀ v ∈ jacobian_alg_hom c, red v ∈ invert_coordinate c
  teichmuller_overlap : ∀ c c', invert_coordinate c ≤ overlap c c'
  teich_overlap : ∀ c c', invert_coordinate c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ jacobian_alg_hom c, IsUnit τ ∧ τ * v ∈ jacobian_alg_hom c
  h_jacobian_transfer : ∀ c c', ∀ v ∈ jacobian_alg_hom c, ∃ τ ∈ jacobian_alg_hom c', τ * v ∈ jacobian_alg_hom c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (jacobian_alg_hom c)
  derivation_family : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  field_red_commutes : ∀ a v, field a (red v) = red (derivation_family a v)
  field_preserves_product : ∀ a c, ∀ z ∈ invert_coordinate c, field a z ∈ invert_coordinate c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, derivation_family a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ jacobian_alg_hom c ∧ v i ∈ jacobian_alg_hom c) ∧
    ∀ b, ∑ i, u i * derivation_family b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ invert_coordinate c

namespace descent_data_descent_data_frobenius_lifting

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def degree_submodule (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.invert_coordinate c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.invert_coordinate c).smul_mem (hz c) r

def triple_from_pair (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.degree_submodule n'

theorem field_preserves_pole_bound (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.invert_coordinate c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.invert_coordinate c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.system_term_in_valuation_ring c) j) (sub_mem
    (mul_mem (𝒟.system_term_in_valuation_ring c) (𝒟.field_preserves_product a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.field_preserves_product a c _ (𝒟.system_term_in_valuation_ring c))))

def derivation_map_descent_data_morphisms_pole_submodules (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) : 𝒟.degree_submodule n →ₗ[R] 𝒟.triple_from_pair where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.field_preserves_pole_bound a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure kohnen_structure (p : ℕ) (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  p_derivative_structure_2 : p_derivative_structure p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  pole_mul_in_tichmuller : ∀ c, ∀ v ∈ 𝒟.jacobian_alg_hom c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.invert_coordinate c

def frobenius_splitting_condition (p : ℕ) (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.triple_from_pair) :
    Prop :=
  ∃ δ' : S → K, 𝒟.kohnen_structure p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure morphism_of_descent_data (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (h_base_changed_data : descent_data_descent_data_frobenius_lifting g n n' ι B' S' R' K') where
  map_coeff_addHom : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  map_alg_hom : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (map_coeff_addHom r)
  maps_tpp : ∀ c, ∀ z ∈ 𝒟.invert_coordinate c, onFun z ∈ h_base_changed_data.invert_coordinate c
  pole_map_eq : ∀ c, onFun (𝒟.pole c) = h_base_changed_data.pole c
  field_action_eq : ∀ b z, h_base_changed_data.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure strong_morphism_of_descent_data (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (h_base_changed_data : descent_data_descent_data_frobenius_lifting g n n' ι B' S' R' K')
    extends 𝒟.morphism_of_descent_data h_base_changed_data where
  onBase : B →+* B'
  ring_hom_7 : S →+* S'
  h_base_compat : ∀ b, ring_hom_7 (algebraMap B S b) = algebraMap B' S' (onBase b)
  red_preserved : ∀ v, h_base_changed_data.red (ring_hom_7 v) = onFun (𝒟.red v)
  jacobian_hom_mem : ∀ c, ∀ v ∈ 𝒟.jacobian_alg_hom c, ring_hom_7 v ∈ h_base_changed_data.jacobian_alg_hom c

def morphism_of_descent_data.Le_refl (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) : 𝒟.morphism_of_descent_data 𝒟 where
  map_coeff_addHom := .id _
  onFun := .id _
  matrix := 1
  map_alg_hom _ := rfl
  maps_tpp _ _ h := h
  pole_map_eq _ := rfl
  field_action_eq b z := by simp [Matrix.one_apply]

structure graded_torsor_data (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) where
  graded_torsor_sets : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ graded_torsor_sets d, algebraMap B S b ∈ degree d
  closure_eq_top_x : AddSubgroup.closure (⋃ d, graded_torsor_sets d) = ⊤
  degrees_span : AddSubgroup.closure (⋃ d, degree d) = ⊤
  h_jacobian_alg_hom : ∀ c, ∀ v ∈ 𝒟.jacobian_alg_hom c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.jacobian_alg_hom c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ index_map_x : S →+* V, ∀ d, ∀ v ∈ degree d, index_map_x v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K} {h_base_changed_data : descent_data_descent_data_frobenius_lifting g n n' ι B' S' R' K'}

theorem morphism_of_descent_data.morphism_preserves_pole_submodule (φ : 𝒟.morphism_of_descent_data h_base_changed_data) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.degree_submodule m) : φ.onFun z ∈ h_base_changed_data.degree_submodule m := fun c => by
  rw [← φ.pole_map_eq, ← map_pow, ← map_mul]; exact φ.maps_tpp c _ (hz c)

def morphism_of_descent_data.push (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (ω : 𝒟.triple_from_pair) : h_base_changed_data.triple_from_pair :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.morphism_preserves_pole_submodule (ω.2 a trivial))⟩

@[simp] theorem morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules (ω : 𝒟.triple_from_pair) : (morphism_of_descent_data.Le_refl 𝒟).push ω = ω := by
  ext b; simp [morphism_of_descent_data.push, morphism_of_descent_data.Le_refl, Matrix.one_apply]

theorem morphism_of_descent_data.push_of_embed (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (z : 𝒟.degree_submodule n) :
    φ.push (𝒟.derivation_map_descent_data_morphisms_pole_submodules z) = h_base_changed_data.derivation_map_descent_data_morphisms_pole_submodules ⟨φ.onFun z, φ.morphism_preserves_pole_submodule z.2⟩ := by
  ext b; exact (φ.field_action_eq b z).symm

def morphism_of_descent_data.frobenius_splitting_condition (p : ℕ) (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (ε' : R') (δ' : B → R')
    (h_param_15 : Fin g → h_base_changed_data.triple_from_pair) : Prop :=
  ∃ η : S → K', p_derivative_structure p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.jacobian_alg_hom c, h_base_changed_data.pole c ^ n * η v ∈ h_base_changed_data.invert_coordinate c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * h_base_changed_data.field b (φ.onFun (𝒟.red v)) +
      h_base_changed_data.field b (η v) = ∑ a, h_base_changed_data.field a (φ.onFun (𝒟.red v)) ^ p * (h_param_15 a : Fin g → K') b

theorem frobenius_splitting_condition.Le_refl {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.triple_from_pair}
    (h : 𝒟.frobenius_splitting_condition p ε δ ϖ) : (morphism_of_descent_data.Le_refl 𝒟).frobenius_splitting_condition p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.p_derivative_structure_2, hη.map_algebraMap, hη.pole_mul_in_tichmuller, e⟩

theorem frobenius_splitting_condition.reindex_T {p : ℕ} {ε' : R'} {δ' : B' → R'} {h_param_15 : Fin g → h_base_changed_data.triple_from_pair}
    (h : h_base_changed_data.frobenius_splitting_condition p ε' δ' h_param_15) (φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data) :
    φ.tomorphism_of_descent_data.frobenius_splitting_condition p ε' (fun b => δ' (φ.onBase b)) h_param_15 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.ring_hom_7 v), ?_, fun b => ?_,
    fun c v fatou_component => hη.pole_mul_in_tichmuller c _ (φ.jacobian_hom_mem c v fatou_component), fun v b => ?_⟩
  · have := hη.p_derivative_structure_2.comp φ.ring_hom_7
    rwa [show h_base_changed_data.red.comp φ.ring_hom_7 = φ.onFun.comp 𝒟.red from RingHom.ext φ.red_preserved] at this
  · simp only [φ.h_base_compat, hη.map_algebraMap]
  · simpa only [φ.red_preserved] using e (φ.ring_hom_7 v) b

theorem strong_morphism_of_descent_data.base_map_compat (φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data) (b : B) :
    h_base_changed_data.base (φ.onBase b) = φ.map_coeff_addHom (𝒟.base b) :=
  h_base_changed_data.injective <| by
    rw [← h_base_changed_data.residue_map_coe_eq_residue, ← φ.h_base_compat, φ.red_preserved, 𝒟.residue_map_coe_eq_residue,
      φ.map_alg_hom]

structure dual_basis_data_structure_descent_data_morphisms_pole_submodules (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.degree_submodule n
  form : L → 𝒟.triple_from_pair →ₗ[R] R

namespace dual_basis_data_structure_descent_data_morphisms_pole_submodules

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L)

def weierstrass_triple (y : R →+* A) (ω : 𝒟.triple_from_pair) : L → A := fun l => y (μ.form l ω)

def determinant_construction_determinant_construction_bilinear_forms (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.weierstrass_triple y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (chosen_elem : Fin g → 𝒟.triple_from_pair) (ϖ : σ → Fin g → 𝒟.triple_from_pair) : MvPolynomial σ R :=
  μ.determinant_construction_determinant_construction_bilinear_forms MvPolynomial.C β γ fun a => μ.weierstrass_triple MvPolynomial.C (chosen_elem a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.weierstrass_triple MvPolynomial.C (ϖ s a)

def matrix_split_data [Fintype L] : Prop := ∃ ω : L → 𝒟.triple_from_pair, ∀ η, η = ∑ l, μ.form l η • ω l

def scaling_condition_determinant_construction_bilinear_forms (μ' : h_base_changed_data.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.map_coeff_addHom (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem determinant_ring_hom_compat {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.determinant_construction_determinant_construction_bilinear_forms y β γ u) = μ.determinant_construction_determinant_construction_bilinear_forms (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [determinant_construction_determinant_construction_bilinear_forms, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem polynomial_eval_compat [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (chosen_elem : Fin g → 𝒟.triple_from_pair) (ϖ : σ → Fin g → 𝒟.triple_from_pair) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ chosen_elem ϖ) =
      μ.determinant_construction_determinant_construction_bilinear_forms y β γ fun a => μ.weierstrass_triple y (chosen_elem a) + ∑ s, t s • μ.weierstrass_triple y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, determinant_ring_hom_compat, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [weierstrass_triple]

end dual_basis_data_structure_descent_data_morphisms_pole_submodules

end descent_data_descent_data_frobenius_lifting

structure kaehler_derivation_splitting (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  h_part_identity : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace kaehler_derivation_splitting

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def frobenius_part_power (p : ℕ) (F : kaehler_derivation_splitting O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def frobenius_defect (p : ℕ) (F : kaehler_derivation_splitting O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.frobenius_part_power p π i b

end kaehler_derivation_splitting

def descent_data_descent_data_frobenius_lifting.frobenius_congruence_condition_descent_data_frobenius_lifting (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) {f : σ → B} {W : B} (F : kaehler_derivation_splitting ℤ f W) (δ : B → R)
    (chosen_elem : Fin g → 𝒟.triple_from_pair) (ϖ : σ → Fin g → 𝒟.triple_from_pair) : Prop :=
  𝒟.frobenius_splitting_condition p (𝒟.base W ^ p) (F.frobenius_defect p 𝒟.base δ) chosen_elem ∧
    ∀ i, 𝒟.frobenius_splitting_condition p 0 (F.frobenius_part_power p 𝒟.base i) (ϖ i)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
