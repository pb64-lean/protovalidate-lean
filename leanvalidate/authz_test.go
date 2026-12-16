package leanvalidate

import (
	"flag"
	"strings"
	"testing"

	validatepb "buf.build/gen/go/bufbuild/protovalidate/protocolbuffers/go/buf/validate"
	authzpb "github.com/petersonbill64/protovalidate-lean/gen/pb64/authz/v1"
	"google.golang.org/protobuf/compiler/protogen"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/pluginpb"
)

func authzPrincipalTestFile() *descriptorpb.FileDescriptorProto {
	return &descriptorpb.FileDescriptorProto{
		Name:    proto.String("pb64/authz/v1/principal.proto"),
		Package: proto.String("pb64.authz.v1"),
		Syntax:  proto.String("proto3"),
		Options: &descriptorpb.FileOptions{GoPackage: proto.String("test/authz")},
		MessageType: []*descriptorpb.DescriptorProto{{
			Name: proto.String("Principal"),
			Field: []*descriptorpb.FieldDescriptorProto{
				{Name: proto.String("id"), Number: proto.Int32(1), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum()},
				{Name: proto.String("roles"), Number: proto.Int32(2), Label: descriptorpb.FieldDescriptorProto_LABEL_REPEATED.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_STRING.Enum()},
			},
		}},
	}
}

func authzTestRequest(t *testing.T, auth *authzpb.MethodAuthorization,
	clientStreaming, serverStreaming bool) *protogen.Plugin {
	t.Helper()

	principal := authzPrincipalTestFile()
	opts := &descriptorpb.MethodOptions{}
	if auth != nil {
		proto.SetExtension(opts, authzpb.E_Method, auth)
	}
	service := &descriptorpb.FileDescriptorProto{
		Name:       proto.String("example/service.proto"),
		Package:    proto.String("example.v1"),
		Syntax:     proto.String("proto3"),
		Options:    &descriptorpb.FileOptions{GoPackage: proto.String("test/example")},
		Dependency: []string{"pb64/authz/v1/principal.proto"},
		MessageType: []*descriptorpb.DescriptorProto{
			{
				Name: proto.String("Request"),
				Field: []*descriptorpb.FieldDescriptorProto{
					{Name: proto.String("user_id"), Number: proto.Int32(1), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum()},
					{Name: proto.String("items"), Number: proto.Int32(2), Label: descriptorpb.FieldDescriptorProto_LABEL_REPEATED.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(), TypeName: proto.String(".example.v1.Item")},
					{Name: proto.String("by_name"), Number: proto.Int32(3), Label: descriptorpb.FieldDescriptorProto_LABEL_REPEATED.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(), TypeName: proto.String(".example.v1.Request.ByNameEntry")},
				},
				NestedType: []*descriptorpb.DescriptorProto{{
					Name: proto.String("ByNameEntry"),
					Field: []*descriptorpb.FieldDescriptorProto{
						{Name: proto.String("key"), Number: proto.Int32(1), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_STRING.Enum()},
						{Name: proto.String("value"), Number: proto.Int32(2), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(), TypeName: proto.String(".example.v1.Item")},
					},
					Options: &descriptorpb.MessageOptions{MapEntry: proto.Bool(true)},
				}},
			},
			{
				Name: proto.String("Item"),
				Field: []*descriptorpb.FieldDescriptorProto{
					{Name: proto.String("optional_a"), Number: proto.Int32(1), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum(), Proto3Optional: proto.Bool(true), OneofIndex: proto.Int32(0)},
					{Name: proto.String("optional_b"), Number: proto.Int32(2), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum(), Proto3Optional: proto.Bool(true), OneofIndex: proto.Int32(1)},
				},
				OneofDecl: []*descriptorpb.OneofDescriptorProto{
					{Name: proto.String("_optional_a")},
					{Name: proto.String("_optional_b")},
				},
			},
			{Name: proto.String("Response")},
		},
		Service: []*descriptorpb.ServiceDescriptorProto{{
			Name: proto.String("ExampleService"),
			Method: []*descriptorpb.MethodDescriptorProto{{
				Name:            proto.String("Create"),
				InputType:       proto.String(".example.v1.Request"),
				OutputType:      proto.String(".example.v1.Response"),
				ClientStreaming: proto.Bool(clientStreaming),
				ServerStreaming: proto.Bool(serverStreaming),
				Options:         opts,
			}},
		}},
	}
	request := &pluginpb.CodeGeneratorRequest{
		ProtoFile:      []*descriptorpb.FileDescriptorProto{principal, service},
		FileToGenerate: []string{"example/service.proto"},
		Parameter:      proto.String("Mpb64/authz/v1/principal.proto=test/authz,Mexample/service.proto=test/example"),
	}
	var flags flag.FlagSet
	gen, err := (protogen.Options{ParamFunc: flags.Set}).New(request)
	if err != nil {
		t.Fatalf("protogen.New: %v", err)
	}
	return gen
}

func externalInputAuthzTestRequest(t *testing.T, constrained bool) *protogen.Plugin {
	t.Helper()
	fieldOptions := &descriptorpb.FieldOptions{}
	if constrained {
		proto.SetExtension(fieldOptions, validatepb.E_Field, validatepb.FieldRules_builder{
			Uint64: validatepb.UInt64Rules_builder{Gt: proto.Uint64(0)}.Build(),
		}.Build())
	}
	request := &descriptorpb.FileDescriptorProto{
		Name:    proto.String("external/request.proto"),
		Package: proto.String("external.v1"),
		Syntax:  proto.String("proto3"),
		Options: &descriptorpb.FileOptions{GoPackage: proto.String("test/external")},
		MessageType: []*descriptorpb.DescriptorProto{{
			Name: proto.String("ExternalRequest"),
			Field: []*descriptorpb.FieldDescriptorProto{{
				Name: proto.String("id"), Number: proto.Int32(1),
				Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(),
				Type:  descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum(), Options: fieldOptions,
			}},
		}},
	}
	methodOptions := &descriptorpb.MethodOptions{}
	proto.SetExtension(methodOptions, authzpb.E_Method,
		&authzpb.MethodAuthorization{RequireAuthenticated: true})
	service := &descriptorpb.FileDescriptorProto{
		Name:       proto.String("example/external_service.proto"),
		Package:    proto.String("example.v1"),
		Syntax:     proto.String("proto3"),
		Options:    &descriptorpb.FileOptions{GoPackage: proto.String("test/example")},
		Dependency: []string{"pb64/authz/v1/principal.proto", "external/request.proto"},
		MessageType: []*descriptorpb.DescriptorProto{{
			Name: proto.String("Response"),
		}},
		Service: []*descriptorpb.ServiceDescriptorProto{{
			Name: proto.String("ExampleService"),
			Method: []*descriptorpb.MethodDescriptorProto{{
				Name: proto.String("Read"), InputType: proto.String(".external.v1.ExternalRequest"),
				OutputType: proto.String(".example.v1.Response"), Options: methodOptions,
			}},
		}},
	}
	requestProto := &pluginpb.CodeGeneratorRequest{
		ProtoFile:      []*descriptorpb.FileDescriptorProto{authzPrincipalTestFile(), request, service},
		FileToGenerate: []string{"example/external_service.proto"},
		Parameter:      proto.String("Mpb64/authz/v1/principal.proto=test/authz,Mexternal/request.proto=test/external,Mexample/external_service.proto=test/example"),
	}
	var flags flag.FlagSet
	gen, err := (protogen.Options{ParamFunc: flags.Set}).New(requestProto)
	if err != nil {
		t.Fatalf("protogen.New: %v", err)
	}
	return gen
}

func localInputWithExternalConstrainedChildRequest(t *testing.T) *protogen.Plugin {
	t.Helper()
	gtZero := func() *descriptorpb.FieldOptions {
		options := &descriptorpb.FieldOptions{}
		proto.SetExtension(options, validatepb.E_Field, validatepb.FieldRules_builder{
			Uint64: validatepb.UInt64Rules_builder{Gt: proto.Uint64(0)}.Build(),
		}.Build())
		return options
	}
	child := &descriptorpb.FileDescriptorProto{
		Name:    proto.String("external/child.proto"),
		Package: proto.String("external.v1"),
		Syntax:  proto.String("proto3"),
		Options: &descriptorpb.FileOptions{GoPackage: proto.String("test/external")},
		MessageType: []*descriptorpb.DescriptorProto{{
			Name: proto.String("Child"),
			Field: []*descriptorpb.FieldDescriptorProto{{
				Name: proto.String("id"), Number: proto.Int32(1),
				Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(),
				Type:  descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum(), Options: gtZero(),
			}},
		}},
	}
	methodOptions := &descriptorpb.MethodOptions{}
	proto.SetExtension(methodOptions, authzpb.E_Method,
		&authzpb.MethodAuthorization{RequireAuthenticated: true})
	service := &descriptorpb.FileDescriptorProto{
		Name:       proto.String("example/nested_service.proto"),
		Package:    proto.String("example.v1"),
		Syntax:     proto.String("proto3"),
		Options:    &descriptorpb.FileOptions{GoPackage: proto.String("test/example")},
		Dependency: []string{"pb64/authz/v1/principal.proto", "external/child.proto"},
		MessageType: []*descriptorpb.DescriptorProto{
			{
				Name: proto.String("RootRequest"),
				Field: []*descriptorpb.FieldDescriptorProto{
					{Name: proto.String("own_id"), Number: proto.Int32(1), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_UINT64.Enum(), Options: gtZero()},
					{Name: proto.String("child"), Number: proto.Int32(2), Label: descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(), TypeName: proto.String(".external.v1.Child")},
				},
			},
			{Name: proto.String("Response")},
		},
		Service: []*descriptorpb.ServiceDescriptorProto{{
			Name: proto.String("ExampleService"),
			Method: []*descriptorpb.MethodDescriptorProto{{
				Name: proto.String("Read"), InputType: proto.String(".example.v1.RootRequest"),
				OutputType: proto.String(".example.v1.Response"), Options: methodOptions,
			}},
		}},
	}
	request := &pluginpb.CodeGeneratorRequest{
		ProtoFile:      []*descriptorpb.FileDescriptorProto{authzPrincipalTestFile(), child, service},
		FileToGenerate: []string{"example/nested_service.proto"},
		Parameter:      proto.String("Mpb64/authz/v1/principal.proto=test/authz,Mexternal/child.proto=test/external,Mexample/nested_service.proto=test/example"),
	}
	var flags flag.FlagSet
	gen, err := (protogen.Options{ParamFunc: flags.Set}).New(request)
	if err != nil {
		t.Fatalf("protogen.New: %v", err)
	}
	return gen
}

func generatedAuthzService(t *testing.T, auth *authzpb.MethodAuthorization,
	clientStreaming, serverStreaming bool) (string, error) {
	t.Helper()
	gen := authzTestRequest(t, auth, clientStreaming, serverStreaming)
	err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean", GenerateGRPC: true})
	if err != nil {
		return "", err
	}
	response := gen.Response()
	if len(response.File) != 1 {
		t.Fatalf("got %d generated files, want 1", len(response.File))
	}
	return response.File[0].GetContent(), nil
}

func TestAuthorizedUnaryGeneration(t *testing.T) {
	got, err := generatedAuthzService(t, &authzpb.MethodAuthorization{
		RequireAuthenticated: true,
		Cel: []*authzpb.CelConstraint{
			{Id: "authz.create.self", Expression: "this.principal.id == this.request.user_id"},
			{Id: "authz.create.editor", Expression: "'editor' in this.principal.roles || 'admin' in this.principal.roles"},
		},
	}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"structure ExampleService.CreatePolicy",
		"Cel.containsBy (fun a b => a == b) \"editor\" (Cel.toList principal.toBase.roles)",
		"structure ExampleService.CreateCall where\n  private mk ::",
		"Except Grpc.DuplicateMethod Grpc.Registry",
		"ensureMethodsAvailable #[",
		"registerAuthenticatedUnaryCodec",
		"Authz.authorize",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("generated service does not contain %q\n%s", want, got)
		}
	}
}

func TestAuthenticationOnlyMethodGeneration(t *testing.T) {
	got, err := generatedAuthzService(t, &authzpb.MethodAuthorization{RequireAuthenticated: true}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"Authentication-only policy", ": Prop := True", ".ok True.intro"} {
		if !strings.Contains(got, want) {
			t.Errorf("generated auth-only service does not contain %q", want)
		}
	}
}

func TestContainerPresenceOnlyAuthorizationIsSupported(t *testing.T) {
	_, err := generatedAuthzService(t, &authzpb.MethodAuthorization{
		RequireAuthenticated: true,
		Cel: []*authzpb.CelConstraint{{
			Id: "presence", Expression: "this.request.items.all(i, has(i.optional_a))",
		}},
	}, false, false)
	if err != nil {
		t.Fatalf("presence-only access below repeated container rejected: %v", err)
	}
}

func TestMethodPolicyRuleNamesAvoidGeneratedDeclarationsAndParameters(t *testing.T) {
	got, err := generatedAuthzService(t, &authzpb.MethodAuthorization{
		RequireAuthenticated: true,
		Cel: []*authzpb.CelConstraint{
			{Id: "mk", Expression: "true"},
			{Id: "principal", Expression: "true"},
			{Id: "request", Expression: "true"},
			{Id: "rec", Expression: "true"},
			{Id: "noConfusion", Expression: "true"},
		},
	}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"mk_1 : true", "principal_1 : true", "request_1 : true", "rec_1 : true", "noConfusion_1 : true"} {
		if !strings.Contains(got, want) {
			t.Errorf("generated policy does not contain collision-safe field %q\n%s", want, got)
		}
	}
}

func TestAuthorizedServerStreamingGeneration(t *testing.T) {
	got, err := generatedAuthzService(t,
		&authzpb.MethodAuthorization{RequireAuthenticated: true}, false, true)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"Grpc.TypedServerStreamingStreamHandler ExampleService.CreateCall",
		"registerAuthenticatedServerStreamingStreamCodec",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("generated server-streaming service does not contain %q", want)
		}
	}
}

func TestAuthorizedMethodRequiresGRPCGeneration(t *testing.T) {
	gen := authzTestRequest(t,
		&authzpb.MethodAuthorization{RequireAuthenticated: true}, false, false)
	err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean"})
	if err == nil || !strings.Contains(err.Error(), "lean_protovalidate_grpc_library") {
		t.Fatalf("got %v, want actionable message-only macro rejection", err)
	}
}

func TestProtectedExternalInputRequiresValidDependency(t *testing.T) {
	gen := externalInputAuthzTestRequest(t, true)
	err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean", GenerateGRPC: true})
	if err == nil || !strings.Contains(err.Error(), "external/request.proto") ||
		!strings.Contains(err.Error(), "valid_deps") {
		t.Fatalf("got %v, want actionable uncovered validated-input rejection", err)
	}
}

func TestProtectedRuleFreeExternalInputMayRemainBase(t *testing.T) {
	gen := externalInputAuthzTestRequest(t, false)
	if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean", GenerateGRPC: true}); err != nil {
		t.Fatalf("rule-free imported input rejected: %v", err)
	}
	got := gen.Response().File[0].GetContent()
	if !strings.Contains(got, "_root_.external.v1.ExternalRequest") {
		t.Fatalf("generated service did not retain rule-free base input\n%s", got)
	}
}

func TestProtectedLocalValidInputRejectsUncoveredConstrainedChild(t *testing.T) {
	gen := localInputWithExternalConstrainedChildRequest(t)
	err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean", GenerateGRPC: true})
	if err == nil || !strings.Contains(err.Error(), "external/child.proto") ||
		!strings.Contains(err.Error(), "valid_deps") {
		t.Fatalf("got %v, want uncovered nested validated-edge rejection", err)
	}
}

func TestAuthorizedInboundStreamingRejected(t *testing.T) {
	auth := &authzpb.MethodAuthorization{RequireAuthenticated: true}
	for _, tc := range []struct {
		name   string
		server bool
		want   string
	}{{"client", false, "client-streaming"}, {"bidi", true, "bidirectional-streaming"}} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := generatedAuthzService(t, auth, true, tc.server)
			if err == nil || !strings.Contains(err.Error(), tc.want) || !strings.Contains(err.Error(), "one inbound request") {
				t.Fatalf("got %v, want precise %s rejection", err, tc.want)
			}
		})
	}
}

func TestInvalidMethodAuthorizationRejected(t *testing.T) {
	tests := []struct {
		name string
		auth *authzpb.MethodAuthorization
		want string
	}{
		{"not-required", &authzpb.MethodAuthorization{}, "require_authenticated: true"},
		{"duplicate-id", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "same", Expression: "true"}, {Id: "same", Expression: "true"}}}, "duplicate CEL constraint id"},
		{"normalized-collision", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "a-b", Expression: "true"}, {Id: "a.b", Expression: "true"}}}, "normalize to Lean name"},
		{"empty-expression", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "empty"}}}, "empty expression"},
		{"free-principal", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "free", Expression: "principal.id == this.request.user_id"}}}, "free identifier(s) principal"},
		{"free-request", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "free", Expression: "this.principal.id == request.user_id"}}}, "free identifier(s) request"},
		{"now", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "time", Expression: "now == now"}}}, "`now` is not permitted"},
		{"non-boolean", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "term", Expression: "this.request.user_id"}}}, "not boolean-valued"},
		{"unknown-path", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "path", Expression: "this.request.missing == 1u"}}}, "component \"missing\" does not exist"},
		{"container-optional-value", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "presence", Expression: "this.request.items.all(i, i.optional_a != i.optional_b)"}}}, "value-or-default view is not yet supported soundly"},
		{"map-value-optional-value", &authzpb.MethodAuthorization{RequireAuthenticated: true, Cel: []*authzpb.CelConstraint{{Id: "presence", Expression: "this.request.by_name.primary.optional_a != this.request.by_name.primary.optional_b"}}}, "value-or-default view is not yet supported soundly"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			_, err := generatedAuthzService(t, tc.auth, false, false)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want error containing %q", err, tc.want)
			}
		})
	}
}

func TestPublicRPCRequiresImportedValidation(t *testing.T) {
	for _, shape := range []struct {
		name           string
		client, server bool
	}{
		{"Unary", false, false}, {"Watch", false, true},
		{"Upload", true, false}, {"Exchange", true, true},
	} {
		t.Run(shape.name, func(t *testing.T) {
			request := externalInputAuthzTestRequest(t, true).Request
			file, service := request.ProtoFile[1], request.ProtoFile[2]
			file.Name = proto.String("examples/common/money.proto")
			file.Package = proto.String("common.v1")
			file.MessageType[0].Name = proto.String("Money")
			service.Dependency[1] = file.GetName()
			svc := service.Service[0]
			// Keep a protected sibling to generate the validated service API.
			svc.Method[0].InputType = proto.String(".example.v1.Response")
			svc.Method = append(svc.Method, &descriptorpb.MethodDescriptorProto{
				Name: proto.String(shape.name), InputType: proto.String(".common.v1.Money"),
				OutputType:      proto.String(".example.v1.Response"),
				ClientStreaming: proto.Bool(shape.client), ServerStreaming: proto.Bool(shape.server),
			})
			cfg := Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean", GenerateGRPC: true}
			gen, err := (protogen.Options{}).New(request)
			if err != nil {
				t.Fatal(err)
			}
			if err := Generate(gen, cfg); err == nil || !strings.Contains(err.Error(), shape.name) ||
				!strings.Contains(err.Error(), "examples/common/money.proto") || !strings.Contains(err.Error(), "valid_deps") {
				t.Fatalf("missing imported request validator: got %v", err)
			}
			cfg.DepModules = map[string]DepModule{file.GetName(): {Base: "MoneyLean", Valid: "MoneyValid"}}
			gen, err = (protogen.Options{}).New(request)
			if err != nil {
				t.Fatal(err)
			}
			if err := Generate(gen, cfg); err != nil {
				t.Fatal(err)
			}
			want := "Authz.validateRequest _root_.common.v1.Valid.Money.validate"
			if shape.client {
				want = "request.mapM (_root_.Protovalidate." + want
			}
			if output := gen.Response().File[0].GetContent(); !strings.Contains(output, want) {
				t.Fatalf("expected %q for covered RPC, got:\n%s", want, output)
			}
		})
	}
}

func TestPublicOnlyStreamRequiresImportedChildValidation(t *testing.T) {
	req := localInputWithExternalConstrainedChildRequest(t).Request
	method := req.ProtoFile[2].Service[0].Method[0]
	method.Options = nil
	method.ClientStreaming = proto.Bool(true)
	gen, err := (protogen.Options{}).New(req)
	if err != nil {
		t.Fatal(err)
	}
	err = Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean", GenerateGRPC: true})
	if err == nil || !strings.Contains(err.Error(), "external/child.proto") || !strings.Contains(err.Error(), "valid_deps") {
		t.Fatalf("expected missing validation for the imported child of a public stream input, got %v", err)
	}
}

func TestBooleanPredicatesAndShorthandIDs(t *testing.T) {
	request := authzTestRequest(t, nil, false, false).Request
	message := request.ProtoFile[1].MessageType[0]
	message.Field = []*descriptorpb.FieldDescriptorProto{
		{Name: proto.String("enabled"), Number: proto.Int32(1), Type: descriptorpb.FieldDescriptorProto_TYPE_BOOL.Enum()},
		{Name: proto.String("disabled"), Number: proto.Int32(2), Type: descriptorpb.FieldDescriptorProto_TYPE_BOOL.Enum()},
		{Name: proto.String("ready"), Number: proto.Int32(3), Type: descriptorpb.FieldDescriptorProto_TYPE_BOOL.Enum(), Options: &descriptorpb.FieldOptions{}},
	}
	message.NestedType = nil
	message.Options = &descriptorpb.MessageOptions{}
	proto.SetExtension(message.Options, validatepb.E_Message, validatepb.MessageRules_builder{
		CelExpression: []string{"this.enabled", "!this.disabled"},
	}.Build())
	proto.SetExtension(message.Field[2].Options, validatepb.E_Field, validatepb.FieldRules_builder{
		CelExpression: []string{"this"},
	}.Build())
	gen, err := (protogen.Options{}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean"}); err != nil {
		t.Fatal(err)
	}
	output := gen.Response().File[0].GetContent()
	for _, expression := range []string{"this.enabled", "!this.disabled", "this"} {
		if !strings.Contains(output, `ruleId := "`+expression+`"`) {
			t.Errorf("missing shorthand rule ID %q", expression)
		}
	}
}

func TestValidatorRejectsFreeNow(t *testing.T) {
	request := authzTestRequest(t, nil, false, false).Request
	message := request.ProtoFile[1].MessageType[0]
	message.Options = &descriptorpb.MessageOptions{}
	proto.SetExtension(message.Options, validatepb.E_Message, validatepb.MessageRules_builder{
		CelExpression: []string{`now < timestamp("2000-01-01T00:00:00Z")`},
	}.Build())
	gen, err := (protogen.Options{}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean"}); err == nil || !strings.Contains(err.Error(), "now") {
		t.Fatalf("expected generation to reject a free clock reference, got %v", err)
	}
}
