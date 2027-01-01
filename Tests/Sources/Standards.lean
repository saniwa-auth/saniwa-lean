import Saniwa.Syntax

actor AS "Authorization Server"

actor Client "Client"

document rfc6749
  "The OAuth 2.0 Authorization Framework"
  version "RFC 6749"
  date "2012-10-01"
  status standard
  url "https://www.rfc-editor.org/rfc/rfc6749"
  keywords
    "1.9"
    "are to be interpreted as described in [RFC2119]"

document rfc7636
  "Proof Key for Code Exchange by OAuth Public Clients"
  version "RFC 7636"
  date "2015-09-01"
  status standard
  url "https://www.rfc-editor.org/rfc/rfc7636"
  keywords "2" "are to be interpreted as described in"

requirement rfc6749/code/reuse-denied
  "Reject a reused authorization code"
  section "4.1.2"
  level MUST
  subject AS
  when "An authorization code is used more than once"
  quote "If an authorization code is used more than once,
    the authorization server MUST deny the request"
  verified no

requirement rfc6749/code/single-use
  "Do not use an authorization code twice"
  section "4.1.2"
  level MUST NOT
  subject Client
  when "The client holds an authorization code"
  quote "  The client MUST NOT use	the authorization code \
    more than once.  "
  verified no

requirement rfc6749/code/reuse-revokes
  "Revoke the tokens issued from a reused code"
  section "4.1.2"
  level SHOULD
  subject AS
  when "An authorization code is used more than once"
  quote "SHOULD revoke (when possible) all tokens previously issued based on that authorization code"
  verified no

requirement rfc6749/token/validate
  "Validate a token request"
  section "4.1.3"
  level MUST
  subject AS
  when "A token request arrives"
  quote "The authorization server MUST:"
  verified no

requirement rfc6749/token/code-valid
  "Verify the authorization code"
  section "4.1.3"
  level none
  under rfc6749/token/validate
  subject AS
  when "A token request arrives"
  quote "verify that the authorization code is valid"
  verified no

requirement rfc6749/token/code-valid/detail
  "Verify the authorization code, one level further down"
  section "4.1.3"
  level none
  under rfc6749/token/code-valid
  subject unspecified
  when "A token request arrives"
  quote "verify that the authorization code is valid"
  verified no

requirement rfc7636/verify/mismatch
  "Reject a code verifier that does not match"
  section "4.6"
  level MUST
  subject AS
  when "The values are not equal"
  quote "If the values are not equal, an error response indicating \"invalid_grant\""
  verified no

design_decision library/design/reuse
  "Revoke tokens when a code is reused"
  reason "A reused code shows that the code leaked"
  relates
    rfc6749/code/reuse-denied
    rfc6749/code/reuse-revokes

design_decision library/design/one-loan-per-book "A book has at most one loan"
  reason "A physical book cannot be lent twice"
